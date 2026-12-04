// Arbitrary-precision GD paths. All real arithmetic, including the innovations,
// uses GMP mpf at the caller's bit precision. Paths terminate at integer grid indices.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <stdexcept>
#include <string>

using R = mpf_class;
using Index = unsigned long;

R rational(long a, unsigned long b) { return R(a) / b; }

// Ratio of uniforms. Draw 0<u<1 and -1<v<1. Accept if v² <= -4 u² log u.
// The accepted region contains exactly the standard normal density in v/u
// after integrating u du, since sqrt(2/e)<1. Compare to log by rational
// upper/lower bounds; most proposals only need the first term.
class Gaussian {
    gmp_randclass rng{gmp_randinit_mt};
    mp_bitcnt_t bits;
public:
    Gaussian(unsigned long seed, mp_bitcnt_t n) : bits(n) { rng.seed(seed); }
    R next() {
        for (;;) {
            R u = rng.get_f(bits), v = rng.get_f(bits);
            if (u == 0) continue;
            v = 2*v-1;
            R vv = v*v, w = 4*u*u, rem = 1-u;
            if (vv <= w*rem) return v/u;
            if (vv*u > w*rem) continue;
            R t = rem/(1+u), t2=t*t, term=2*t, sum=term;
            R threshold = vv/w;
            // -ln u = 2 (t+t³/3+...), with geometric tail bound.
            for (unsigned long j=3;;j+=2) {
                if (threshold <= sum) return v/u;
                term *= t2;
                R next = term/j;
                if ((threshold-sum)*(1-t2) > next) break;
                R prev = sum;
                sum += next;
                if (sum == prev) break; // resolved to working precision
            }
        }
    }
};

void emit(const char* type, int model, Index inv, int seed, Index k,
          const R& q, const R& u, const R& b, const R& d) {
    std::cout << type << ',' << model << ',' << inv << ',' << seed << ',' << k
              << ',' << q << ',' << u << ',' << b << ',' << d << '\n';
}

void one_dim(int model, Index inv) {
    const R curvature[] = {0,2,1,0,2,2,2,2,3};
    const R hr2[] = {0,-2,0,-1,0,0,0,0,0};
    const R phi[] = {0,0,0,0,0,rational(1,8),rational(1,8),rational(1,10),0};
    const R psi[] = {0,0,0,0,rational(1,64),0,rational(1,64),rational(1,20),0};
    R eps = 1/R(inv), delta=sqrt(eps), x=delta, y=0;
    Index last=model==8 ? 5*inv : inv/2, every=model==8 ? inv : last/10;
    for (Index k=0;k<=last;++k) {
        R sharp=y*(1+curvature[model]*y/2), sr=1+curvature[model]*y;
        R hr=-1+hr2[model]*y, xx=x*x;
        if (k%every==0)
            emit(model==8?"S3":"S1", model,inv,0,k,xx/eps,sharp/delta,-sr*hr,sr*sr);
        // The referee's binary64 int(0.5/1e-5) produced 49999,
        // hence the diagnostic indices were spaced by 4999.
        if (model==7 && inv==100000 && k%4999==0 && k<=49990)
            emit("GRID", model,inv,0,k,xx/eps,sharp/delta,-sr*hr,sr*sr);
        R xn=-x*(1+sharp+3*phi[model]*x+4*psi[model]*xx);
        y-=sr*xx/2+eps*hr;
        x=xn;
    }
    if (model==8) emit("AFTER",model,inv,0,last+1,x*x/eps,0,0,0);
}

void two_dim(int model, Index inv) {
    const R q[] = {0,1,rational(1,2)};
    R psi=model==2?rational(1,64):R(0);
    R eps=1/R(inv), delta=sqrt(eps), x=delta, r=0, z=0;
    for(Index k=0;k<=inv;++k) {
        R g=1+z/2, sharp=r*(g+r), sr=g+2*r, sz=r/2;
        R hr=-(1+z)+q[model]*r, hz=-1-r, xx=x*x;
        if(k%(inv/20)==0)
            emit("S2",model,inv,0,k,xx/eps,sharp/delta,-(sr*hr+sz*hz),sr*sr+sz*sz);
        x=-x*(1+sharp+4*psi*xx);
        r-=sr*xx/2+eps*hr;
        z-=sz*xx/2+eps*hz;
    }
}

void exit_run(Index den, int num) {
    R eps=R(num)/den, q=eps, y=0;
    for(Index k=1;k<=30*den/num;++k) {
        R multiplier=1+y+y*y, next=y+(1+2*y)*(eps-q/2);
        // GMP's signed, machine-word limb exponent easily covers these paths,
        // including the exponentially small q near the exit.
        q*=multiplier*multiplier;
        if(abs(next)>rational(1,4)) {
            emit("S4",num,den,0,k,next,q,y,0);
            return;
        }
        y=next;
    }
    throw std::runtime_error("exit not reached");
}

void noise(int model, Index inv, int seed, mp_bitcnt_t bits) {
    Gaussian normal(seed,bits);
    const R c[] = {rational(3,10),rational(3,5),1};
    R eps=1/R(inv),delta=sqrt(eps), x=delta, r=0, z=0;
    R nu=model<=1 ? R(sqrt(delta))* (model==0?delta:eps) : c[model-2]*delta;
    R err=0, sumr=0, sumz=0,t=0;
    Index last=model<=1?inv:3*inv/5, start=2*inv/5;
    for(Index k=1;k<=last;++k) {
        R xx=x*x;
        x=-(1+r+r*r)*x+nu*normal.next();
        R zn=z+eps*(1+r);
        r+=eps*(1+z)-(1+2*r)*xx/2;
        z=zn;
        t+=eps;
        if(model<=1) {
            R dif=abs(r)+abs(z-t);
            if(dif>err) err=dif;
        } else if(k>=start) { sumr+=r; sumz+=z; }
    }
    if(model<=1){
        emit("S5a",model,inv,seed,last,x*x/eps,r/delta,1+z,1);
        emit("ERR",model,inv,seed,last,err,0,0,0);
    } else {
        emit("S5b",model,inv,seed,last,sumr/(last-start+1),sumz/(last-start+1),0,0);
    }
}

// Sliding model on the growing slow horizon t = 1/sqrt(eps).
void neutral_long(Index n, int seed) {
    const R eps = 1/(R(n)*n);
    const Index end = n*n*n;
    R q = seed == 0 ? R(1) : rational(1,4), r=0, z=0, proxy_max=0;
    for (Index k=0; k<=end; ++k) {
        const R b=1+z, rho=q/(2*b), p=n*r*(1+r);
        const R diff=rho-1;
        const R weight=rho < 1 ? rho : R(1);
        const R major=p*p+b*diff*diff/weight;
        const R proxy_squared=major*major/(4*b);
        if (proxy_squared>proxy_max) proxy_max=proxy_squared;
        if (k%(end/64)==0)
            emit("B3",seed,n,0,k,q,p,b,1);
        if (k==end) break;
        const R multiplier=1+r+r*r;
        const R next_q=q*multiplier*multiplier;
        const R next_r=r+eps*(b-(1+2*r)*q/2);
        z+=eps*(1+r);
        r=next_r;
        q=next_q;
    }
    emit("B3MAX",seed,n,0,end,proxy_max,0,0,0);
}

int main(int argc, char** argv) {
    if(argc!=3) return 1;
    auto bits=std::stoul(argv[1]);
    mpf_set_default_prec(bits);
    std::cout<<std::setprecision(bits*301/1000+2);
    std::string mode=argv[2];
    if(mode=="det") {
        for(auto inv:{10000UL,100000UL,1000000UL}){
            for(int j=0;j<9;++j) one_dim(j,inv);
            for(int j=0;j<3;++j) two_dim(j,inv);
        }
        for(auto den:{1000UL,10000UL,100000UL,1000000UL}) {
            if(den!=1000) exit_run(den,3);
            exit_run(den,1);
        }
    } else if(mode=="grid"){
        one_dim(7,100000);
    } else if(mode=="noise"){
        for(auto inv:{10000UL,100000UL,1000000UL,2000000UL})
            for(int j:{0,1})
                for(int seed=0;seed<(inv>=1000000?6:12);++seed) noise(j,inv,seed,bits);
        for(auto inv:{10000UL,100000UL,1000000UL})
            for(int j:{2,3,4})
                for(int seed=0;seed<6;++seed) noise(j,inv,seed,bits);
    } else if (mode=="neutral") {
        for (auto n : {16UL,32UL,64UL,128UL,256UL})
            for (int seed : {0,1}) neutral_long(n,seed);
    } else return 1;
}
