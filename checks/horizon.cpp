// Spherical power at fixed tau for a smooth layer close to the horizon.
// Build with clang++ -O3 -std=c++17 horizon.cpp -o horizon
// Run ./horizon for the three regression levels, or set parameters as in
// ./horizon 0.9 0.1 0.0001 0.00005 192 0.02 36 48
// Arguments: tau, log lapse change, center-1, half width, Gaussian nodes,
// maximum step in log(r-1)/phase, far end z = omega r, optional k cutoff.
// Floating-point quadrature and initial-value integration. No interval claims.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

using C = std::complex<double>;
const C I(0, 1);
const double pi = std::acos(-1.0);

struct Pair {
  C a, b;
  double H, W;
  Pair operator+(Pair x) const { return {a+x.a,b+x.b,H+x.H,W+x.W}; }
  Pair operator*(double c) const { return {a*c,b*c,H*c,W*c}; }
};

// Modified midpoint extrapolated through order six.
template<class Field>
Pair step(double x, Pair y, double h, Field field) {
  Pair f = field(x, y);
  auto midpoint = [&](int n) {
    double d = h / n;
    Pair u = y, v = y + f*d;
    for (int l = 1; l < n; ++l) {
      Pair z = u + field(x + l*d, v)*(2*d);
      u = v;
      v = z;
    }
    return (v + u + field(x+h, v)*d)*.5;
  };
  Pair p = midpoint(2), q = midpoint(4), r = midpoint(6);
  Pair a = q + (q + p*(-1))*(1./3);
  Pair b = r + (r + q*(-1))*.8;
  return b + (b + a*(-1))*.125;
}

// Compact transition from 1 to 0 and its negative derivative.
struct Cut { double chi, beta; };
Cut cut(double x) {
  if (x <= -1) return {1,0};
  if (x >= 1) return {0,0};
  double p = 1 - x*x, u = 2*x/p, q = std::exp(-std::abs(u));
  return {(x > 0 ? q : 1)/(1+q), 2*(1+x*x)*q/((1+q)*(1+q)*p*p)};
}

struct Exterior {
  double tau, L, center, d;
  double a, qi, y0, y1, r1;
  Exterior(double t, double l, double c, double width):
      tau(t), L(l), center(c), d(width), a(std::exp(-l)), qi(1-t/a),
      y0(c-width), y1(c+width), r1(1+y1) {
    assert(tau > 0 && tau <= 1 && a > 0 && L >= 0 && qi >= -1e-15);
    assert(y0 > 0 && d >= 0 && y1 < 2);
  }

  Pair layer(Pair X, double w, double h) const {
    // H = r f, W = r^2 Q. V=2(E-S)=0, A=exp(-L chi).
    // For the regression case W starts positive and remains below 0.106.
    // The source 1-W/r^2 is positive, which keeps H positive.
    // Both sides use the exact charged exterior with the relevant mass.
    X.H = y0 * (y0 + tau/a) / (1+y0);
    X.W = qi;
    auto field = [&](double x, Pair Y) {
      auto taper = cut(x);
      double r = 1 + center + d*x, u = L*taper.beta;
      double e = w*d*std::exp(L*taper.chi)*r/Y.H;
      assert(Y.H > 0 && Y.W >= -1e-14);
      return Pair{e*Y.b, -e*Y.a - (2*d/r)*Y.b,
                  d*(1-Y.W/(r*r))-2*u*Y.H, u*(r*r-5*r*Y.H-Y.W)};
    };
    int n = int(std::ceil(2 * std::max(1., w*d/y0/tau) / h));
    for (int j = 0; j < n; ++j)
      X = step(-1.+2.*j/n, X, 2./n, field);
    assert(X.H > 0 && X.W >= -1e-14 && X.W < r1*r1);
    return X;
  }

  // At the outer endpoint use H to avoid subtracting two almost equal
  // numbers in r^2 f = (r-r1)(r+r1-mu) + r1 H(r1).
  double mode(double k, double h, double z, double& fluxError) const {
    double w = tau*k/(4*pi);
    const double join = 2;
    auto integrate = [&](double from, double to, Pair X, bool left, auto phase) {
      auto field = [&](double x, Pair Y) {
        double y = std::exp(x), r = 1+y;
        double e = phase(y,r);
        double b = (left ? -2 : 2)*y/r;
        return Pair{e*Y.b, -e*Y.a+b*Y.b,0,0};
      };
      double end = std::log(to), s = to > from ? 1 : -1;
      for (double x = std::log(from); (end-x)*s > 0;) {
        double y = std::exp(x);
        double dx = s*std::min(std::abs(end-x),
            h/std::max(1.,phase(y,1+y)));
        dx = (x+dx)-x;
        X = step(x,X,dx,field);
        x += dx;
      }
      return X;
    };
    // X=(phi,phi_*/w) starts with unit horizon flux.
    auto core = [&](double y,double r) { return w*r*r/(tau+a*y); };
    Pair X = integrate(std::exp(-40.), y0, {1,-I,0,0}, true, core);
    X = layer(X,w,h);
    double mu = r1-X.H+X.W/r1, nu = X.W, poly1 = r1*X.H;
    assert(2*r1 > mu);
    auto tail = [&](double y,double r) {
      return w*r*r*y / ((y-y1)*(r+r1-mu)+poly1);
    };
    X = integrate(y1, join, X, true, tail);

    // F=-r^2 psi_*, G=w r^2 psi. The overall outgoing phase cancels.
    C b[37] = {1}, m = 1, zm = 0;
    for (int j = 2; j <= 36; ++j) {
      b[j] = (j*(j-1.)*b[j-1] - mu*w*(j-1)*(j-1)*b[j-2] +
          (j>2 ? nu*w*w*(j-1)*(j-2)*b[j-3] : C{})) / (2.*j*I);
      C t = b[j] / std::pow(z,j);
      m += t;
      zm -= double(j)*t;
    }
    double f = 1 - mu*w/z + nu*w*w/(z*z);
    Pair F = integrate(z/w-1, join, {(f-I*z)*m-f*zm,z*m,0,0}, false, tail);
    double flux = std::imag(std::conj(X.a)*X.b)*(1+join)*(1+join);
    double adjointFlux = std::imag(std::conj(F.a)*F.b)/(w*w*(1+join)*(1+join));
    fluxError = std::max(fluxError, std::max(std::abs(flux+1), std::abs(adjointFlux-1)));
    return 1/std::norm(F.a*X.a+F.b*X.b);
  }
};

std::vector<std::pair<double,double>> gauss(int n, double top) {
  std::vector<std::pair<double,double>> out;
  for (int j = 0; j < n; ++j) {
    double x = std::cos(pi*(j+.75)/(n+.5)), dp = 0;
    for (int k = 0; k < 10; ++k) {
      double p = 1, q = x;
      for (int l = 2; l <= n; ++l) {
        double r = ((2*l-1)*x*q - (l-1)*p)/l;
        p = q;
        q = r;
      }
      dp = n*(p-x*q)/(1-x*x);
      x -= q/dp;
    }
    double k = (1+x)*(top/2);
    double wt = top/((1-x*x)*dp*dp);
    out.emplace_back(k,wt*15*k*k*k/(std::pow(pi,4)*std::expm1(k)));
  }
  return out;
}

struct Result {
  double ref, trial, diff, flux;
};

Result integrate(double tau, double L, double offset, double d,
                 int n, double h, double z, double top) {
  assert(z > 3*tau*top/(4*pi));
  Exterior rn(tau,0,offset,d), trial(tau,L,offset,d);
  double ref=0,sum=0,diff=0,flux=0;
  auto Y=trial.layer({},0,h);
  for(auto [k,wt]:gauss(n,top)){
    double D=rn.mode(k,h,z,flux), T=trial.mode(k,h,z,flux);
    ref+=wt*D;
    sum+=wt*T;
    diff+=wt*(T-D);
  }
  std::printf("tau %.9g L %.9g center-1 %.10g d %.10g n %d h %.6g z %.6g top %.3g Qh %.15g Wout %.15g Hout %.15g mu %.15g RN %.15g trial %.15g diff %.12g maxFlux %.3g\n",
      tau,L,offset,d,n,h,z,top,trial.qi,Y.W,Y.H,trial.r1-Y.H+Y.W/trial.r1,ref,sum,diff,flux);
  return {ref,sum,diff,flux};
}

int main(int argc, char **argv) {
  if (argc == 1) {
    auto sample = [](int n, double h, double z, double top) {
      return integrate(.9,.1,.0001,.00005,n,h,z,top);
    };
    Result a = sample(96,.04,28,48);
    Result b = sample(192,.02,36,48);
    Result c = sample(384,.01,44,60);
    // Compare the normalized powers, their directly accumulated difference,
    // the effect of resolution and conservation of both wave fluxes.
    bool ok = std::abs(c.ref - 1.79295309552530) < 5e-11 &&
              std::abs(c.trial - 1.79295183551775) < 5e-11 &&
              std::abs(c.diff + 1.26000755e-6) < 1e-12 &&
              std::abs(a.diff-b.diff) < 5e-11 &&
              std::abs(b.diff-c.diff) < 1e-12 &&
              a.flux < 1e-8 && b.flux < 1e-9 && c.flux < 1e-9;
    if (!ok) {
      std::fprintf(stderr,"Near-horizon regression failed.\n");
      return 1;
    }
    return 0;
  }
  if (argc != 8 && argc != 9) {
    std::fprintf(stderr,"Usage: %s [tau L center_offset half_width nodes step z [k_max]]\n",argv[0]);
    return 2;
  }
  double tau=std::atof(argv[1]), L=std::atof(argv[2]);
  double offset=std::atof(argv[3]), d=std::atof(argv[4]);
  int n=std::atoi(argv[5]); double h=std::atof(argv[6]),z=std::atof(argv[7]);
  double top=argc==9 ? std::atof(argv[8]) : 48;
  if (!(tau>0 && tau<=1 && L>=0 && L<=-std::log(tau)+1e-15 &&
        d>=0 && offset>d && offset+d<2 && n>=2 && h>0 && h<1 &&
        top>0 && z>3*tau*top/(4*pi))) {
    std::fprintf(stderr,"Arguments outside integration range.\n");
    return 2;
  }
  integrate(tau,L,offset,d,n,h,z,top);
}
