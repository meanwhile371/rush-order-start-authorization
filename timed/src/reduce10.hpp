#pragma once
#include "block9.hpp"
namespace hold10 {
using Mask=pw::Mask;
inline int lo(Mask w){unsigned long z;_BitScanForward64(&z,w);return int(z);}
// Maximum elements in the first-operation order, union over possible first conflicts.
struct Reduction{
    Mask before[64]{},source[64]{},target[64]{};
    int pairs=0;
    explicit Reduction(const pw::Window& win){
        for(auto& r:win.rows)if(!before[r.k])before[r.k]=r.ancestors;
        for(auto& r:win.rows){
            Mask keep=r.ancestors;
            for(Mask z=keep;z;z&=z-1){
                int m=lo(z);keep&=~(before[m]&~pw::bit(m));
            }
            source[r.k]|=keep;
        }
        for(int m=0;m<win.d.m;++m){
            for(Mask z=source[m];z;z&=z-1){target[lo(z)]|=pw::bit(m);++pairs;}
        }
    }
};
}
