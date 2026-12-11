/*
 * CheckedShamirMC.h
 *
 * Shamir opening through a king, as IndirectShamirMC: t + 1 parties send
 * their share to party 0, which reconstructs and sends the value to all.
 * Every opened (share, value) pair is recorded, and MaliciousAtlas::check()
 * verifies all of them at once: it opens one random linear combination of
 * the shares, with coefficients in an extension field, with full error
 * detection, and compares it with the same combination of the values each
 * party received. A wrong value, an inconsistent sharing or a king that sends
 * different values to different parties is caught except with probability
 * about 1/p^6. MP-SPDZ runs the check right after every opening instruction,
 * before the values are used.
 */

#ifndef PROTOCOLS_CHECKEDSHAMIRMC_H_
#define PROTOCOLS_CHECKEDSHAMIRMC_H_

#include "ShamirMC.h"
#include "MaliciousShamirMC.h"

#include <vector>

/** Values opened since the last check, shared by the instances of a thread */
template<class T>
class OpenStore
{
public:
    std::vector<T> shares;
    std::vector<typename T::open_type> values;

    static OpenStore& local()
    {
        static thread_local OpenStore store;
        return store;
    }

    size_t size() const { return shares.size(); }

    void release()
    {
        std::vector<T>().swap(shares);
        std::vector<typename T::open_type>().swap(values);
    }
};

/**
 * Openings go through the king (IndirectShamirMC); MaliciousShamirMC is the
 * base only for reconstruct(), which private outputs use with full error
 * detection.
 */
template<class T>
class CheckedShamirMC : public MaliciousShamirMC<T>
{
public:
    CheckedShamirMC() {}
    CheckedShamirMC(const typename T::mac_key_type&, int = 0, int = 0) {}
    CheckedShamirMC(const typename T::mac_key_type&, Names&, int = 0, int = 0) {}

    void init_open(const Player& P, int n = 0)
    {
        MaliciousShamirMC<T>::init_open(P, n);
        MAC_Check_Base<T>::init_open(P, n);
    }

    void prepare_open(const T& secret, int n = -1)
    {
        MAC_Check_Base<T>::prepare_open(secret, n);
    }

    void exchange(const Player& P)
    {
        size_t before = this->values.size();
        IndirectShamirMC<T>::exchange(P);
        auto& store = OpenStore<T>::local();
        assert(this->values.size() - before == this->secrets.size());
        for (size_t i = 0; i < this->secrets.size(); i++)
        {
            store.shares.push_back(this->secrets[i]);
            store.values.push_back(this->values[before + i]);
        }
    }

    typename T::open_type finalize_raw()
    {
        return MAC_Check_Base<T>::finalize_raw();
    }

    array<typename T::open_type*, 2> finalize_several(size_t n)
    {
        return MAC_Check_Base<T>::finalize_several(n);
    }

    void POpen_Begin(vector<typename T::open_type>& values, const vector<T>& S, const Player& P)
    {
        MAC_Check_Base<T>::POpen_Begin(values, S, P);
    }

    void POpen_End(vector<typename T::open_type>& values, const vector<T>& S, const Player& P)
    {
        MAC_Check_Base<T>::POpen_End(values, S, P);
    }

    void POpen(vector<typename T::open_type>& values, const vector<T>& S, const Player& P)
    {
        MAC_Check_Base<T>::POpen(values, S, P);
    }
};

#endif /* PROTOCOLS_CHECKEDSHAMIRMC_H_ */
