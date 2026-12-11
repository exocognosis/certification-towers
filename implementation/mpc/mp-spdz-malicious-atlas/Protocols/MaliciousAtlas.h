/*
 * MaliciousAtlas.h
 *
 * ATLAS with security with abort against a malicious minority (t < n/2), for
 * prime fields too small for MAC or sacrifice checks, such as the ML-DSA field.
 *
 * Multiplication is the semi-honest ATLAS one, which a malicious minority can
 * only make return x y + e for an error e chosen independently of the honest
 * inputs (Genkin et al., STOC 2014). Every product is recorded, and all
 * products since the last check are verified before every opening that the
 * program marks as checked (reveal() rather than reveal(False)), by a
 * distributed zero-knowledge proof of the inner-product claim they combine
 * into (Boneh et al., CRYPTO 2019; Goyal, Song and Zhu, CRYPTO 2020). Its
 * challenges are drawn from E = F_p[X]/(X^6 - alpha). Openings go through a
 * king and are recorded (CheckedShamirMC); the same check verifies them with
 * one random combination opened with error detection (MaliciousShamirMC).
 * Over GF(2^k) (the binary circuit of malicious-atlas-party-binchk.x) the
 * challenges are drawn from GF(2^k) itself (K = 1), which must have k >= 128.
 * MP-SPDZ runs the check before and after every opening instruction. The
 * reference model of the product check, with its tests, is
 * scripts/committee_signing/dzk_model.py in the lattice-aggregation repository.
 */

#ifndef PROTOCOLS_MALICIOUSATLAS_H_
#define PROTOCOLS_MALICIOUSATLAS_H_

#include "Atlas.h"

#include <array>
#include <type_traits>
#include <vector>

/** Element of F_p[X]/(X^K - alpha) */
template<class U, int K>
class ExtElement
{
public:
    std::array<U, K> c;

    static U alpha;
    static void init_alpha();

    ExtElement() {}
    ExtElement(const U& x) { c[0] = x; }

    ExtElement operator+(const ExtElement& other) const;
    ExtElement operator-(const ExtElement& other) const;
    ExtElement operator*(const ExtElement& other) const;
    ExtElement operator*(const U& x) const;
    bool operator==(const ExtElement& other) const { return c == other.c; }
    bool operator!=(const ExtElement& other) const { return not (*this == other); }

    void randomize(PRNG& G);
};

/** Sharing of an element of the extension: one sharing per coefficient */
template<class T, int K>
class ExtShare
{
public:
    typedef typename T::open_type U;

    std::array<T, K> c;

    ExtShare() {}
    ExtShare(const T& x) { c[0] = x; }

    ExtShare operator+(const ExtShare& other) const;
    ExtShare operator-(const ExtShare& other) const;
    ExtShare operator*(const ExtElement<U, K>& a) const;
    ExtShare operator*(const U& a) const;
};

/** Products recorded since the last check, shared by the protocol instances of a thread */
template<class T>
class DZKStore
{
public:
    // single products x y = z
    std::vector<T> x, y, z;
    // inner products: operands dot_x, dot_y, product j over [dot_end[j-1], dot_end[j])
    std::vector<T> dot_x, dot_y, dot_z;
    std::vector<size_t> dot_end;

    size_t n_products = 0, n_checks = 0;

    static DZKStore& local()
    {
        static thread_local DZKStore store;
        return store;
    }

    size_t size() const { return z.size() + dot_z.size(); }
    void clear();
    void release();
};

/**
 * Degree K of the challenge field E over the share field U: E = F_p[X]/(X^6 - alpha)
 * for prime fields; E = GF(2^k) itself (K = 1) in characteristic 2. There X^6 - alpha
 * is always reducible, (X^3 - sqrt(alpha))^2, as every element of GF(2^k) is a square;
 * and GF(2^k) is used only with k >= 128 (check_field()).
 */
template<class U>
constexpr int ext_degree()
{
    return std::remove_cv_t<decltype(U::prime_field)>::value ? 6 : 1;
}

template<class T>
class MaliciousAtlas : public ProtocolBase<T>
{
public:
    typedef typename T::open_type U;
    static const int K = ext_degree<U>();
    static const int FAN_IN = 8;
    static const int CHECK_BATCH = 2000;

    typedef ExtElement<U, K> E;
    typedef ExtShare<T, K> ES;

private:
    Atlas<T> internal;  // the program's multiplications
    Atlas<T> checker;   // the check's own products and randomness, in small batches

    std::vector<std::array<T, 2>> operands;
    size_t next_operand;

    std::vector<T> dot_x, dot_y;
    std::vector<size_t> dot_end;
    size_t next_dot;

    DZKStore<T>& store;

    void record_operands(const T& x, const T& y);

    // the check
    std::vector<T> randoms(int n);
    std::vector<U> open(const std::vector<T>& shares);
    E coin();
    void prepare_ext_dot(const ES* a, const ES* b, size_t length);
    ES finalize_ext_dot();
    std::vector<E> basis(int count, const E& point);
    E fold_point();
    void verify();
    void verify_openings();
    static void check_field();
    static const char* domain();

public:
    static const bool uses_triples = false;

    Player& P;

    MaliciousAtlas(Player& P);

    MaliciousAtlas branch()
    {
        return P;
    }

    int get_n_relevant_players()
    {
        return internal.get_n_relevant_players();
    }

    void init_mul();
    void prepare_mul(const T& x, const T& y, int n = -1);
    void exchange();
    T finalize_mul(int n = -1);

    void init_dotprod();
    void prepare_dotprod(const T& x, const T& y);
    void next_dotprod();
    T finalize_dotprod(int length);

    T get_random();

    void check();

    /// record a claim x y = z without a multiplication (x x = x checks that x is a bit in GF(2^k))
    static void record_product(const T& x, const T& y, const T& z);

    /// a public seed from a coin, for checks outside the protocol (daBits)
    octetStream coin_seed();
};

#endif /* PROTOCOLS_MALICIOUSATLAS_H_ */
