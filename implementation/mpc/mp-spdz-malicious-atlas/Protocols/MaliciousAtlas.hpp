/*
 * MaliciousAtlas.hpp
 *
 */

#ifndef PROTOCOLS_MALICIOUSATLAS_HPP_
#define PROTOCOLS_MALICIOUSATLAS_HPP_

#include "MaliciousAtlas.h"
#include "CheckedShamirMC.h"
#include "Atlas.hpp"
#include "Tools/Exceptions.h"

#include <cstdlib>
#include <cstdio>

// --- the extension field ------------------------------------------------------

template<class U, int K>
U ExtElement<U, K>::alpha;

template<class U, int K>
void ExtElement<U, K>::init_alpha()
{
    static_assert(K == 6, "only X^6 - alpha is implemented");
    // X^6 - a is irreducible over F_p when 6 | p - 1 and a is neither a square
    // nor a cube; take the smallest such a.
    long p = U::pr().get_si();
    if ((p - 1) % 6 != 0)
        throw runtime_error("the extension F_p[X]/(X^6 - alpha) needs 6 | p - 1");
    auto power = [](U base, long e)
    {
        U res = 1;
        while (e)
        {
            if (e & 1)
                res = res * base;
            base = base * base;
            e >>= 1;
        }
        return res;
    };
    for (long a = 2; a < 1000; a++)
        if (not (power(U(a), (p - 1) / 2) == U(1))
                and not (power(U(a), (p - 1) / 3) == U(1)))
        {
            alpha = a;
            return;
        }
    throw runtime_error("no irreducible X^6 - alpha found");
}

template<class U, int K>
ExtElement<U, K> ExtElement<U, K>::operator+(const ExtElement& other) const
{
    ExtElement res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] + other.c[i];
    return res;
}

template<class U, int K>
ExtElement<U, K> ExtElement<U, K>::operator-(const ExtElement& other) const
{
    ExtElement res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] - other.c[i];
    return res;
}

template<class U, int K>
ExtElement<U, K> ExtElement<U, K>::operator*(const ExtElement& other) const
{
    std::array<U, 2 * K - 1> t;
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++)
            t[i + j] += c[i] * other.c[j];
    for (int i = 2 * K - 2; i >= K; i--)
        t[i - K] += alpha * t[i];
    ExtElement res;
    for (int i = 0; i < K; i++)
        res.c[i] = t[i];
    return res;
}

template<class U, int K>
ExtElement<U, K> ExtElement<U, K>::operator*(const U& x) const
{
    ExtElement res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] * x;
    return res;
}

template<class U, int K>
void ExtElement<U, K>::randomize(PRNG& G)
{
    for (auto& x : c)
        x.randomize(G);
}

template<class T, int K>
ExtShare<T, K> ExtShare<T, K>::operator+(const ExtShare& other) const
{
    ExtShare res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] + other.c[i];
    return res;
}

template<class T, int K>
ExtShare<T, K> ExtShare<T, K>::operator-(const ExtShare& other) const
{
    ExtShare res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] - other.c[i];
    return res;
}

template<class T, int K>
ExtShare<T, K> ExtShare<T, K>::operator*(const ExtElement<U, K>& a) const
{
    std::array<T, 2 * K - 1> t;
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++)
            t[i + j] += c[i] * a.c[j];
    for (int i = 2 * K - 2; i >= K; i--)
        t[i - K] += t[i] * ExtElement<U, K>::alpha;
    ExtShare res;
    for (int i = 0; i < K; i++)
        res.c[i] = t[i];
    return res;
}

template<class T, int K>
ExtShare<T, K> ExtShare<T, K>::operator*(const U& a) const
{
    ExtShare res;
    for (int i = 0; i < K; i++)
        res.c[i] = c[i] * a;
    return res;
}

template<class T>
void DZKStore<T>::release()
{
    std::vector<T>().swap(x);
    std::vector<T>().swap(y);
    std::vector<T>().swap(z);
    std::vector<T>().swap(dot_x);
    std::vector<T>().swap(dot_y);
    std::vector<T>().swap(dot_z);
    std::vector<size_t>().swap(dot_end);
}

template<class T>
void DZKStore<T>::clear()
{
    x.clear();
    y.clear();
    z.clear();
    dot_x.clear();
    dot_y.clear();
    dot_z.clear();
    dot_end.clear();
}

// --- test-only error injection --------------------------------------------------

#ifdef DZK_TEST_INJECTION
/**
 * DZK_INJECT=party:index:amount makes that party add amount to its share of
 * product number index (counted from 0 over the whole run) before the degree
 * reduction, which adds an error to the product. DZK_INJECT_BIN does the same
 * for the products of the binary circuit (over GF(2^k), where amount is read as
 * a bit pattern), which are counted separately.
 */
template<bool BINARY>
struct DZKInjection
{
    int party = -1;
    long index = -1, amount = 0;

    static DZKInjection& get()
    {
        static DZKInjection res = []()
        {
            DZKInjection x;
            const char* spec = getenv(BINARY ? "DZK_INJECT_BIN" : "DZK_INJECT");
            if (spec)
                sscanf(spec, "%d:%ld:%ld", &x.party, &x.index, &x.amount);
            return x;
        }();
        return res;
    }

    template<class U>
    U apply(int me, size_t product, U value)
    {
        if (me == party and long(product) == index)
        {
            fprintf(stderr, "DZK test: party %d adds %ld to %sproduct %ld\n", me, amount,
                    BINARY ? "binary " : "", index);
            value += U(amount);
        }
        return value;
    }
};
#endif

// --- the protocol -------------------------------------------------------------

template<class T>
MaliciousAtlas<T>::MaliciousAtlas(Player& P) :
        internal(P), checker(P), next_operand(0), next_dot(0),
        store(DZKStore<T>::local()), P(P)
{
    // A preset buffer size is used as given, so the checks do not draw
    // preprocessing batches of the program's size (MP-SPDZ's -b).
    checker.buffer_size = CHECK_BATCH;
    // Over GF(2^k), E is the share field itself and has no alpha.
    if constexpr (std::remove_cv_t<decltype(U::prime_field)>::value)
        if (E::alpha.is_zero())
            E::init_alpha();
}

template<class T>
void MaliciousAtlas<T>::init_mul()
{
    operands.clear();
    next_operand = 0;
    internal.init_mul();
}

template<class T>
void MaliciousAtlas<T>::prepare_mul(const T& x, const T& y, int)
{
    operands.push_back({{x, y}});
    U product = x * y;
#ifdef DZK_TEST_INJECTION
    product = DZKInjection<K == 1>::get().apply(P.my_num(), store.n_products, product);
#endif
    store.n_products++;
    internal.prepare(product);
}

template<class T>
void MaliciousAtlas<T>::exchange()
{
    internal.exchange();
}

template<class T>
T MaliciousAtlas<T>::finalize_mul(int)
{
    T res = internal.finalize_mul();
    auto& op = operands.at(next_operand++);
    store.x.push_back(op[0]);
    store.y.push_back(op[1]);
    store.z.push_back(res);
    return res;
}

template<class T>
void MaliciousAtlas<T>::init_dotprod()
{
    dot_x.clear();
    dot_y.clear();
    dot_end.clear();
    next_dot = 0;
    internal.init_mul();
}

template<class T>
void MaliciousAtlas<T>::prepare_dotprod(const T& x, const T& y)
{
    dot_x.push_back(x);
    dot_y.push_back(y);
}

template<class T>
void MaliciousAtlas<T>::next_dotprod()
{
    size_t begin = dot_end.empty() ? 0 : dot_end.back();
    U sum;
    for (size_t i = begin; i < dot_x.size(); i++)
        sum += dot_x[i] * dot_y[i];
#ifdef DZK_TEST_INJECTION
    sum = DZKInjection<K == 1>::get().apply(P.my_num(), store.n_products, sum);
#endif
    store.n_products++;
    dot_end.push_back(dot_x.size());
    internal.prepare(sum);
}

template<class T>
T MaliciousAtlas<T>::finalize_dotprod(int)
{
    T res = internal.finalize_mul();
    size_t begin = next_dot == 0 ? 0 : dot_end.at(next_dot - 1);
    size_t end = dot_end.at(next_dot++);
    store.dot_x.insert(store.dot_x.end(), dot_x.begin() + begin, dot_x.begin() + end);
    store.dot_y.insert(store.dot_y.end(), dot_y.begin() + begin, dot_y.begin() + end);
    store.dot_end.push_back(store.dot_x.size());
    store.dot_z.push_back(res);
    return res;
}

template<class T>
T MaliciousAtlas<T>::get_random()
{
    return internal.get_random();
}

template<class T>
void MaliciousAtlas<T>::record_product(const T& x, const T& y, const T& z)
{
    auto& store = DZKStore<T>::local();
    store.x.push_back(x);
    store.y.push_back(y);
    store.z.push_back(z);
}

template<class T>
octetStream MaliciousAtlas<T>::coin_seed()
{
    check_field();
    octetStream seed_os;
    for (auto& x : coin().c)
        x.pack(seed_os);
    return seed_os.hash();
}

template<class T>
void MaliciousAtlas<T>::check()
{
    if (store.size())
    {
        verify();
        store.clear();
    }
    if (OpenStore<T>::local().size())
        verify_openings();
}

// --- the check ------------------------------------------------------------------

template<class T>
void MaliciousAtlas<T>::check_field()
{
    // Over GF(2^k) the challenges come from the share field itself, so its size
    // is the soundness: refuse anything below GF(2^128), such as the GF(2^40) of
    // MP-SPDZ's default binary and gf2n types.
    if constexpr (K == 1)
        if (U::degree() < 128)
            throw runtime_error("the malicious ATLAS check needs GF(2^k) with k >= 128, "
                    "not GF(2^" + to_string(U::degree()) + ")");
}

template<class T>
const char* MaliciousAtlas<T>::domain()
{
    // verbose lines of the binary circuit are tagged, the prime-field ones unchanged
    return K == 1 ? "binary " : "";
}

template<class T>
std::vector<T> MaliciousAtlas<T>::randoms(int n)
{
    std::vector<T> res;
    for (int i = 0; i < n; i++)
        res.push_back(checker.get_random());
    return res;
}

template<class T>
std::vector<typename T::open_type> MaliciousAtlas<T>::open(
        const std::vector<T>& shares)
{
    MaliciousShamirMC<T> MC;
    std::vector<U> res;
    MC.POpen(res, shares, P);
    MC.Check(P);
    return res;
}

template<class T>
typename MaliciousAtlas<T>::E MaliciousAtlas<T>::coin()
{
    auto values = open(randoms(K));
    E res;
    for (int i = 0; i < K; i++)
        res.c[i] = values[i];
    return res;
}

template<class T>
void MaliciousAtlas<T>::prepare_ext_dot(const ES* a, const ES* b, size_t length)
{
    // local share of each coefficient of sum_j a_j b_j, then one degree reduction each
    std::array<U, 2 * K - 1> t;
    for (size_t j = 0; j < length; j++)
        for (int i = 0; i < K; i++)
            for (int k = 0; k < K; k++)
                t[i + k] += a[j].c[i] * b[j].c[k];
    for (int i = 2 * K - 2; i >= K; i--)
        t[i - K] += E::alpha * t[i];
    for (int i = 0; i < K; i++)
        checker.prepare(t[i]);
}

template<class T>
typename MaliciousAtlas<T>::ES MaliciousAtlas<T>::finalize_ext_dot()
{
    ES res;
    for (int i = 0; i < K; i++)
        res.c[i] = checker.finalize_mul();
    return res;
}

template<class T>
std::vector<typename MaliciousAtlas<T>::E> MaliciousAtlas<T>::basis(int count,
        const E& point)
{
    // Lagrange basis on 1 .. count, evaluated at point
    std::vector<E> res;
    for (int i = 1; i <= count; i++)
    {
        E num = U(1);
        U den = 1;
        for (int j = 1; j <= count; j++)
            if (j != i)
            {
                num = num * (point - E(U(j)));
                den = den * (U(i) - U(j));
            }
        res.push_back(num * den.invert());
    }
    return res;
}

template<class T>
void MaliciousAtlas<T>::verify_openings()
{
    // one random combination of all values opened through the king, opened
    // again with error detection
    check_field();
    auto& opens = OpenStore<T>::local();
    octetStream seed_os;
    for (auto& x : coin().c)
        x.pack(seed_os);
    PRNG G;
    G.SetSeed(seed_os.hash().get_data());
    ES combination;
    E expected, theta;
    for (size_t i = 0; i < opens.size(); i++)
    {
        theta.randomize(G);
        for (int k = 0; k < K; k++)
            combination.c[k] += opens.shares[i] * theta.c[k];
        expected = expected + theta * opens.values[i];
    }
    size_t n_opened = opens.size();
    opens.release();
    auto opened = open(std::vector<T>(combination.c.begin(), combination.c.end()));
    E got;
    for (int k = 0; k < K; k++)
        got.c[k] = opened[k];
    if (getenv("DZK_VERBOSE"))
        fprintf(stderr, "DZK %sopening check: %zu values, %s\n", domain(), n_opened,
                got == expected ? "passed" : "FAILED");
    if (got != expected)
        throw mac_fail("opening check failed: an opened value was wrong");
}

template<class T>
typename MaliciousAtlas<T>::E MaliciousAtlas<T>::fold_point()
{
    // a public random point outside 1 .. m, where the Lagrange basis is nonzero
    while (true)
    {
        E rho = coin();
        bool clash = false;
        for (int i = 1; i <= FAN_IN; i++)
            clash |= rho == E(U(i));
        if (not clash)
            return rho;
    }
}

template<class T>
void MaliciousAtlas<T>::verify()
{
    CODE_LOCATION
    check_field();
    const int m = FAN_IN;
    size_t n_tuples = store.size();

    // a random padding product (r, s, r s) keeps the opened values uniform
    auto padding = randoms(2 * K);
    ES r, s;
    for (int i = 0; i < K; i++)
    {
        r.c[i] = padding[i];
        s.c[i] = padding[K + i];
    }
    checker.init_mul();
    prepare_ext_dot(&r, &s, 1);
    checker.exchange();
    ES Z = finalize_ext_dot();

    // the padding with coefficient 1, every product with a random coefficient
    octetStream seed_os;
    for (auto& x : coin().c)
        x.pack(seed_os);
    octetStream seed = seed_os.hash();
    PRNG G;
    G.SetSeed(seed.get_data());
    E theta;
    auto scale = [](const T& x, const E& e)
    {
        ES res;
        for (int k = 0; k < K; k++)
            res.c[k] = x * e.c[k];
        return res;
    };
    for (size_t j = 0; j < store.z.size(); j++)
    {
        theta.randomize(G);
        Z = Z + scale(store.z[j], theta);
    }
    for (size_t j = 0; j < store.dot_z.size(); j++)
    {
        theta.randomize(G);
        Z = Z + scale(store.dot_z[j], theta);
    }

    // The first level streams over the record instead of storing theta_j x_j:
    // position 0 is the padding, position k > 0 is element k - 1 of the record,
    // and position k goes to part k % m at index k / m. The coefficients are
    // drawn again from the same seed for each pass.
    class Walker
    {
        const DZKStore<T>& st;
        PRNG G;
        E theta;
        size_t next = 0, dot = 0;
        long product = -1;

    public:
        Walker(const DZKStore<T>& st, const octet* seed) : st(st)
        {
            G.SetSeed(seed);
        }
        void get(ES& x, T& y)
        {
            size_t singles = st.z.size(), e = next++, id;
            const T* xp;
            const T* yp;
            if (e < singles)
            {
                id = e;
                xp = &st.x[e];
                yp = &st.y[e];
            }
            else
            {
                size_t d = e - singles;
                while (st.dot_end[dot] <= d)
                    dot++;
                id = singles + dot;
                xp = &st.dot_x[d];
                yp = &st.dot_y[d];
            }
            while (product < long(id))
            {
                theta.randomize(G);
                product++;
            }
            for (int k = 0; k < K; k++)
                x.c[k] = *xp * theta.c[k];
            y = *yp;
        }
    };
    size_t length = 1 + store.z.size() + store.dot_x.size();
    size_t size = (length + m - 1) / m;
    auto gather = [&](Walker& w, size_t j, ES* xs, T* ys)
    {
        for (int i = 0; i < m; i++)
        {
            size_t k = j * m + i;
            if (k == 0)
            {
                xs[0] = r;
                ys[0] = {};
            }
            else if (k < length)
                w.get(xs[i], ys[i]);
            else
            {
                xs[i] = {};
                ys[i] = {};
            }
        }
    };

    // local shares of the coefficients of sums of products, before reduction
    typedef std::array<U, 2 * K - 1> Acc;
    auto add_ext = [](Acc& acc, const ES& a, const ES& b)
    {
        for (int i = 0; i < K; i++)
            for (int k = 0; k < K; k++)
                acc[i + k] += a.c[i] * b.c[k];
    };
    auto add_base = [](Acc& acc, const ES& a, const T& y)
    {
        for (int i = 0; i < K; i++)
            acc[i] += a.c[i] * y;
    };
    auto prepare_acc = [this](Acc& acc)
    {
        for (int i = 2 * K - 2; i >= K; i--)
            acc[i - K] += E::alpha * acc[i];
        for (int i = 0; i < K; i++)
            checker.prepare(acc[i]);
    };

    // First level, with Y in F_p (6 instead of 36 products per term).
    std::vector<ES> X, Y;
    {
        std::vector<std::vector<U>> b;  // Lagrange basis at the points m + 1 .. 2m - 1
        for (int point = m + 1; point < 2 * m; point++)
        {
            b.push_back({});
            for (auto& x : basis(m, E(U(point))))
                b.back().push_back(x.c[0]);
        }
        std::vector<Acc> direct(m - 1), interpolated(m - 1);
        std::vector<ES> xs(m);
        std::vector<T> ys(m);
        Walker w(store, seed.get_data());
        for (size_t j = 0; j < size; j++)
        {
            gather(w, j, xs.data(), ys.data());
            for (int i = 0; i < m - 1; i++)
                if (j == 0 and i == 0)
                    add_ext(direct[0], r, s);
                else
                    add_base(direct[i], xs[i], ys[i]);
            for (int p = 0; p < m - 1; p++)
            {
                ES f = xs[0] * b[p][0];
                for (int i = 1; i < m; i++)
                    f = f + xs[i] * b[p][i];
                if (j == 0)
                {
                    ES g = s * b[p][0];
                    for (int i = 1; i < m; i++)
                        g = g + ES(ys[i]) * b[p][i];
                    add_ext(interpolated[p], f, g);
                }
                else
                {
                    T g = ys[0] * b[p][0];
                    for (int i = 1; i < m; i++)
                        g += ys[i] * b[p][i];
                    add_base(interpolated[p], f, g);
                }
            }
        }
        checker.init_mul();
        for (auto& acc : direct)
            prepare_acc(acc);
        for (auto& acc : interpolated)
            prepare_acc(acc);
        checker.exchange();
        std::vector<ES> h;
        ES last = Z;
        for (int i = 0; i < m - 1; i++)
        {
            h.push_back(finalize_ext_dot());
            last = last - h.back();
        }
        h.push_back(last);
        for (int point = m + 1; point < 2 * m; point++)
            h.push_back(finalize_ext_dot());

        E rho = fold_point();
        auto be = basis(m, rho);
        X.resize(size);
        Y.resize(size);
        Walker w2(store, seed.get_data());
        for (size_t j = 0; j < size; j++)
        {
            gather(w2, j, xs.data(), ys.data());
            X[j] = xs[0] * be[0];
            Y[j] = j == 0 ? s * be[0] : scale(ys[0], be[0]);
            for (int i = 1; i < m; i++)
            {
                X[j] = X[j] + xs[i] * be[i];
                Y[j] = Y[j] + scale(ys[i], be[i]);
            }
        }
        auto bh = basis(2 * m - 1, rho);
        Z = h[0] * bh[0];
        for (int i = 1; i < 2 * m - 1; i++)
            Z = Z + h[i] * bh[i];
        store.release();
    }
    int levels = 1;

    // later levels: the claim <X, Y> = Z on m parts becomes one on a part
    while (X.size() > 1)
    {
        while (X.size() % m)
        {
            X.push_back({});
            Y.push_back({});
        }
        size_t size = X.size() / m;
        checker.init_mul();
        for (int i = 0; i < m - 1; i++)
            prepare_ext_dot(&X[i * size], &Y[i * size], size);
        std::vector<ES> fx(size), gy(size);
        for (int point = m + 1; point < 2 * m; point++)
        {
            auto b = basis(m, E(U(point)));
            for (size_t j = 0; j < size; j++)
            {
                fx[j] = X[j] * b[0].c[0];
                gy[j] = Y[j] * b[0].c[0];
                for (int i = 1; i < m; i++)
                {
                    fx[j] = fx[j] + X[i * size + j] * b[i].c[0];
                    gy[j] = gy[j] + Y[i * size + j] * b[i].c[0];
                }
            }
            prepare_ext_dot(fx.data(), gy.data(), size);
        }
        checker.exchange();
        std::vector<ES> h;
        ES last = Z;
        for (int i = 0; i < m - 1; i++)
        {
            h.push_back(finalize_ext_dot());
            last = last - h.back();
        }
        h.push_back(last);
        for (int point = m + 1; point < 2 * m; point++)
            h.push_back(finalize_ext_dot());

        E rho = fold_point();
        auto b = basis(m, rho);
        for (size_t j = 0; j < size; j++)
        {
            fx[j] = X[j] * b[0];
            gy[j] = Y[j] * b[0];
            for (int i = 1; i < m; i++)
            {
                fx[j] = fx[j] + X[i * size + j] * b[i];
                gy[j] = gy[j] + Y[i * size + j] * b[i];
            }
        }
        auto bh = basis(2 * m - 1, rho);
        ES new_z = h[0] * bh[0];
        for (int i = 1; i < 2 * m - 1; i++)
            new_z = new_z + h[i] * bh[i];
        X.swap(fx);
        Y.swap(gy);
        Z = new_z;
        levels++;
    }

    // the last claim is a single product; open it and check it
    std::vector<T> last;
    for (auto v : {&X[0], &Y[0], &Z})
        for (int i = 0; i < K; i++)
            last.push_back(v->c[i]);
    auto opened = open(last);
    E x, y, z;
    for (int i = 0; i < K; i++)
    {
        x.c[i] = opened[i];
        y.c[i] = opened[K + i];
        z.c[i] = opened[2 * K + i];
    }
    store.n_checks++;
    if (getenv("DZK_VERBOSE"))
        fprintf(stderr, "DZK %scheck %zu: %zu products, %d levels, %s\n",
                domain(), store.n_checks, n_tuples, levels, x * y == z ? "passed" : "FAILED");
    if (x * y != z)
        throw mac_fail("product check failed: a multiplication was incorrect");
}

#endif /* PROTOCOLS_MALICIOUSATLAS_HPP_ */
