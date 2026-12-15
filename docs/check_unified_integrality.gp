\\ gp -fq < docs/check_unified_integrality.gp
\\ Verifies unified Z_p[[u,x]] integrality of F_D and Q_D - Q_D'/d_p,
\\ mirror-map integrality exp(J_D(x)) in Z_p[[x]], constant valuation v_p(u_{p^k}),
\\ unified W_p overlap T_p for all D in {2,3,4,6} and p not dividing D,
\\ and E_{-1} Frobenius polynomials at p = 3, 5.

check(ok, msg) = if(!ok, error(msg));
dd(q,p) = sum(j=0, p-1, q^j);
UU(h) = [1,h; 0,1];
KK(q,p,c) = [1, dd(q,p)*c; 0, dd(q,p)];
jet(q,p,g) = -(p-1)*g*(1+q)/(2*p);
cob(q,p,g) = -g*(1-1/dd(q,p));
hh(q,p,g,n) = {
  my(z=q, H=-g);
  for(j=0, n-1, H += (q-1)*(jet(z,p,g) - cob(z,p,g))/(z-1); z = z^p);
  H
};
periodD(D, s, X, n) = {
  my(q=s^D, F=1, G=0, Y=0, Z=1, a=1, b=0, u1, u2, w, jq);
  for(j=1, n,
    u1 = s^(D*(j-1)+1); u2 = s^(D*j-1); w = q^j;
    a *= X * (1-u1)*(1-u2) / (1-w)^2;
    b += (q-1) * (2*w/(1-w) - u1/(1-u1) - u2/(1-u2));
    jq = (1-w)/(1-q);
    F += a; G += a*b; Y += a*jq; Z += a*(jq*b + w)
  );
  [F, G; Y, Z]
};
stepD(D, s, X) = {
  my(q=s^D, a=(1-s)*(1-s^(D-1))/(1-q)^2);
  [1, q-1; (q-1)*a*X/(1-q*X), (1+(q-s-s^(D-1))*X)/(1-q*X)]
};
check_int(S, p, msg) = {
  my(v = Vec(S), c);
  for(i=1, #v,
    c = Vec(v[i]);
    for(j=1, #c,
      if(c[j] != 0, check(valuation(c[j], p) >= 0, msg))
    )
  )
};
multinomial_u(D, n) = {
  if(D==2, (2*n)!^2 / (n!^4 * 16^n),
  if(D==3, (3*n)! / (n!^3 * 27^n),
  if(D==4, (4*n)! / (n!^2 * (2*n)! * 64^n),
           (6*n)! / (n! * (2*n)! * (3*n)! * 432^n))))
};
{
Ds = [2, 3, 4, 6];
Cs = [16, 27, 64, 432];
\\ 1. Multinomial identities for u_n across all four D
for(id=1, 4,
  D = Ds[id]; a = 1/D; b = 1 - a;
  for(n=0, 12,
    un = prod(j=0, n-1, (j+a)*(j+b)) / (n!)^2;
    check(un == multinomial_u(D, n), Str("multinomial mismatch D=", D, " n=", n))
  )
);
\\ 2. Formal Z_p[[u,x]] integrality across p^2 for all four D and p not dividing D
int_cases = [[2,3,29,7],[2,5,27,6],[3,2,18,7],[3,5,27,6],[4,3,29,7],[4,5,27,6],[6,5,27,6],[6,7,15,6]];
for(ic=1, #int_cases,
  D = int_cases[ic][1]; p = int_cases[ic][2]; N = int_cases[ic][3]; M = int_cases[ic][4];
  u_ser = u + O(u^M);
  s = (1 + u_ser)^(1/D); q = 1 + u_ser;
  sp = (1 + u_ser)^(p/D); qp = q^p; dp = (qp - 1)/u_ser;
  F = 1 + O(x^(N+1)); G = O(x^(N+1));
  a0 = 1 + O(u^M); b0 = O(u^M);
  for(n=1, N,
    a0 *= (1 - s^(D*(n-1)+1))*(1 - s^(D*n-1)) / (1 - q^n)^2;
    b0 += u_ser * (2*q^n/(1-q^n) - s^(D*(n-1)+1)/(1-s^(D*(n-1)+1)) - s^(D*n-1)/(1-s^(D*n-1)));
    F += a0 * x^n; G += a0 * b0 * x^n
  );
  Fp = 1 + O(x^(N+1)); Gp = O(x^(N+1));
  ap = 1 + O(u^M); bp = O(u^M);
  for(n=1, N\p,
    ap *= (1 - sp^(D*(n-1)+1))*(1 - sp^(D*n-1)) / (1 - qp^n)^2;
    bp += (qp - 1) * (2*qp^n/(1-qp^n) - sp^(D*(n-1)+1)/(1-sp^(D*(n-1)+1)) - sp^(D*n-1)/(1-sp^(D*n-1)));
    Fp += ap * x^(p*n); Gp += ap * bp * x^(p*n)
  );
  Q = G / F; Qp = Gp / Fp;
  check_int(F, p, Str("F int D=",D," p=",p));
  check_int(Q - Qp/dp, p, Str("Q-Q'/d_p int D=",D," p=",p));
  print("Integrality OK: D=", D, " p=", p, " through x^", N, ", u^", M-1)
);
\\ 3. Sharp radius v_p(u_{p^k}), mirror maps, nonvanishing log_p(C_D), and unified W_p overlap
for(id=1, 4,
  D = Ds[id]; C = Cs[id]; a = 1/D; b = 1 - a;
  forprime(p=2, 7,
    if(D % p != 0,
      v1 = valuation(a*b, p);
      check(v1 == 0 || v1 == 1, "v1 bound");
      for(k=1, 3,
        check(valuation(multinomial_u(D, p^k), p) == v1, Str("radius D=",D," p=",p))
      );
      f = 1 + sum(n=1, 20, multinomial_u(D, n)*x^n) + O(x^21);
      g = sum(n=1, 20, multinomial_u(D, n)*sum(j=0, n-1, 1/(j+a)+1/(j+b)-2/(j+1))*x^n) + O(x^21);
      S = exp(g/f);
      for(n=1, 20, check(valuation(polcoef(S, n), p) >= 0, Str("mirror D=",D," p=",p)));
      gam = log(C + O(p^90));
      check(valuation(gam, p) < 10, Str("log_p C_D nonzero D=",D," p=",p));
      u0 = if(p==2, 4, p) + O(p^90);
      q = 1 + u0; s = q^(1/D); X = p + O(p^90);
      H = hh(q, p, gam, 24); Hp = hh(q^p, p, gam, 24);
      M = periodD(D, s, X, 55); W = periodD(D, s^p, X^p, 55);
      A = stepD(D, s, X);
      sc = A*M*UU(H) - periodD(D, s, q*X, 55)*UU(H)*UU(q-1);
      P = M * KK(q, p, jet(q, p, gam)) * W^(-1);
      df = P * W * UU(Hp) - M * UU(H) * KK(q, p, 0);
      sv = vecmin(vector(4, j, valuation(sc[1+(j-1)%2, 1+(j>2)], p)));
      dv = vecmin(vector(4, j, valuation(df[1+(j-1)%2, 1+(j>2)], p)));
      check(sv >= 25 && dv >= 20, Str("W_p overlap D=",D," p=",p));
      print("Overlap OK: D=", D, " p=", p, " v_p(log C_D)=", valuation(gam, p), " shift=", sv, " overlap=", dv)
    )
  )
);
\\ 4. Legendre fiber E_{-1}: Y^2 = X^3 - X centralizer data at p=3, 5
E = ellinit([0, 0, 0, -1, 0]);
check(ellap(E, 3) == 0 && ellap(E, 5) == -2, "E_{-1} traces");
print("Unified integrality and overlap checks passed");
}
