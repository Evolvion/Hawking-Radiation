// Finite smooth releases at three prescribed temperatures.
// See outer-certificate.md for the change in analytic estimates.
#include "hot/bounds.hpp"

struct Release : Exterior {
  Release(int numerator, int denominator) {
    assert(numerator == 5600 || numerator == 5675 || numerator == 5680);
    assert(denominator == 0 || denominator == 500 || denominator == 10000);
    B center = B(32)/5;
    B height = denominator == 0 ? B(0) : B(1)/denominator;
    tau = B(numerator)/100000;
    d = B(1)/20;
    inner = center-d-1;
    A = 1+expm1(-height);
    delta = tau/A;
    q = 1-delta;
    B H0 = inner*(1 - q/(1+inner));
    assert(q > B(94)/100 && q < B(95)/100 && A > B(99)/100);
    assert(H0 > B(453)/100 && H0 < B(457)/100);
    if (denominator) {
      R = center+d;
      smooth(H0,{center,height,89,96,195,200});
    } else {
      R = center-d;
      H = H0;
      nu = q;
    }
    mu = R + nu/R - H;
    p = H*R;
    b = 2*R - mu;
    assert(mu > 1 && mu < 2 && nu > 0 && nu < 1);
  }
};

// Propagate the core column to the inner edge of the release, then match
// inside the same layer and outer radial solver as in hot-certificate.cpp.
Node node(const Release &g, const B &mid, const B &cosine) {
  B w0 = mid*g.tau/(4*pi()), w = w0*(1+cosine/5);
  B z = join_z*(1+cosine/5);
  B x = B(1)/100000;
  Vector incoming(core(g.delta,w/g.tau,x));
  Exterior core_coefficients;
  core_coefficients.R = 1;
  core_coefficients.b = g.delta;
  core_coefficients.p = 0;
  B frequency = w/g.A;
  int panels = 0;
  while (true) {
    assert(++panels < 5000 && x > 0);
    B r = 1+x, p = x*(x+g.delta);
    B h1 = 3*p/(20*(2*x+g.delta)), h2 = 6*p/(25*frequency*r*r);
    B h = h1 < h2 ? h1 : h2;
    bool last = !(x+h < g.inner);
    B next = last ? g.inner : (x+h).midpoint();
    Step s(x,next-x,frequency,core_coefficients,true);
    assert(incoming.norm_bound() < 4*unit);
    incoming.real = s.propagate(incoming.real);
    incoming.imag = s.propagate(incoming.imag);
    incoming.center(4);
    if (last) break;
    x = next;
  }
  return match(g,w0,w,z,incoming);
}

constexpr int bands = 86, top = 36;

void check_bounds() {
  static_assert(bands == 86 && top == 36);
  const B tau_max = B(5680)/100000;
  const B w0 = (B(5)/6)*top*tau_max/(4*pi()), w = w0*4/3;
  assert(w0 < B(136)/1000 && top*tau_max/(4*pi()) < B(163)/1000);
  assert(w/tau_max < B(10)/3 && 2*w < 3 && w*w < 1);

  // The Frobenius series at v=10^-5 has coefficient norm <=sqrt(2) 120^n.
  const B z0 = B(120)/100000;
  assert(62*(B(3)/2)/(1-B(18)/120) < 120);
  assert(sqrt(B(2))/(1-z0) < 2);
  B core_error = 2*power(z0,core_order+1);
  assert(core_error < 1/power(B(10),18));

  // Length from the core cutoff through the layer, then to the matching radius.
  assert(expm1(B(66)/5) > 535000);
  assert((B(535)/100 + (B(66)/5)/(B(56)/1000))/(B(99)/100) < 245);
  assert(48+w0*246 < 82);
  check_common_bounds(core_error);
}

void compare(int numerator, int denominator, int lower, int upper,
             const Interpolator &table) {
  std::printf("tau=%d/100000, L=1/%d\n",numerator,denominator);
  Integral base(Release(numerator,0),table,top,bands);
  Integral trial(Release(numerator,denominator),table,top,bands);
  B limit = 1/power(B(10),10);
  assert(base.tail < limit && trial.tail < limit);
  // Each omitted integral is nonnegative and below 0.1 nanounits.
  const B band = (trial.compact-base.compact)*1000000000;
  assert(10*band > 10*lower+1 && 10*band < 10*upper-1);
  std::printf("%d < 10^10 (smooth band - RN band) < %d\n",10*lower+1,10*upper-1);
  B rn = base.with_tails("RN");
  B smooth = trial.with_tails("Smooth");
  B change = (smooth-rn)*1000000000;
  assert(change > lower && change < upper);
  std::printf("%d < 10^9 (smooth - RN) < %d\n",lower,upper);
  std::fflush(stdout);
}

int main() {
  check_bounds();
  const Interpolator table;
  compare(5600,500,-4882,-4874,table);
  compare(5675,10000,-16,-8,table);
  compare(5680,10000,14,22,table);
  std::puts("Three cold spherical power comparisons verified.");
}
