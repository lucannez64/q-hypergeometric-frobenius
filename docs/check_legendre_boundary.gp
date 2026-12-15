\\ gp -fq docs/check_legendre_boundary.gp
default(realprecision,100);
test(b,msg)=if(!b,error(msg));
step(s,x)=[1,s^2-1;(s^2-1)*x/(1+s)^2/(1-s^2*x),(1+(s^2-2*s)*x)/(1-s^2*x)];
weight(s,d)=(1-s^(2*d))/(1-s^2);
frame(s,x,L,N)={
  my(q=s^2,a=1,b=0,F=1,H=L,D=0,J=1,u,v,e);
  for(n=1,N,
    u=s^(2*n-1); v=q^n;
    a*=x*((1-u)/(1-v))^2;
    b+=2*(q-1)*(v/(1-v)-u/(1-u));
    e=(1-v)/(1-q);
    F+=a; H+=a*(L+b);
    D+=a*e; J+=a*(e*(L+b)+v)
  );
  [F,H;D,J]
};
classic(y,N)={
  my(a=1,b=0,F=1,H=0,D=0,J=1);
  for(n=1,N,
    a*=y*((2*n-1)/(2*n))^2; b+=4*(1/(2*n-1)-1/(2*n));
    F+=a; H+=a*b; D+=n*a; J+=a*(1+n*b)
  );
  [F,H;D,J]
};
phi(s,x,p,c,N)={
  my(d=weight(s,p));
  frame(s,x,0,N)*[1,d*c;0,d]*frame(s^p,x^p,0,N)^(-1)
};
hasse(z,x,p)=sum(n=0,(p-1)/2,prod(j=1,n,((1-z^(2*j-1))/(1-z^(2*j)))^2)*x^n);
boundary(z,x,p)=[hasse(z,x,p),0;(hasse(z,z^2*x,p)-hasse(z,x,p))/(z^2-1),0];
\\ Exact coefficient at s=z using cancellation of the zero factors.
coeffcheck(p,z,K)={
  my(a=1,b=0,h=(p-1)/2,k,l,t0,u,v,aa,bb);
  for(n=1,p*K+p-1,
    k=n\p; l=n%p; u=2*n-1; v=2*n;
    if(u%p,a*=(1-z^u)^2,a*=u^2; b+=4*p/u);
    if(v%p,a/=(1-z^v)^2,a/=v^2; b-=4*p/v);
    aa=binomial(2*k,k)^2/16^k*prod(j=1,l,((1-z^(2*j-1))/(1-z^(2*j)))^2);
    bb=4*sum(j=k+1,2*k,1/j);
    t0=if(l>h,0,a);
    test(t0==aa && t0*b==aa*bb,"exact block coefficients")
  )
};
{
x0=1/3; N=210;
forprime(p=3,7,
  z=Mod(t,polcyclo(p,t)); coeffcheck(p,z,10);
  B=boundary(z,x0,p); C=matid(2);
  for(j=0,p-1,C=step(z,z^(2*j)*x0)*C);
  test(C*B==B && C!=matid(2),"curvature fixed line");
  test(step(z,x0)*B==boundary(z,z^2*x0,p),"boundary shift");
  w=exp(2*Pi*I/p); T=boundary(w,x0,p); K=classic(x0^p,N);
  for(j=1,3,
    r=1.-10^(-6*j); s=r*w; q=s^2; d=weight(s,p);
    L=log(x0)+I; M=frame(s,x0,L,N); D=[1,0;0,d];
    V=frame(s^p,x0^p,d*L,N); W=M*D;
    test(abs(matdet(W)/d-1/(1-x0))<1e-63,"Wronskian");
    test(abs((D*M)[1,2])>1e-7/(1-r),"left scaling pole");
    P=phi(s,x0,p,0,N); Pc=phi(s,x0,p,2,N);
    test(norml2(W*V^(-1)-P)<1e-120,"log cancellation");
    test(abs(matdet(P)/d-(1-x0^p)/(1-x0))<1e-63,"ratio determinant");
    test(norml2(step(s,x0)*Pc-phi(s,q*x0,p,2,N)*step(s^p,x0^p))<1e-120,"transport");
    err=sqrt(norml2(W-T*K)); ep=sqrt(norml2(P-T));
    test(max(err,ep)<100*(1-r) && sqrt(norml2(Pc-T))<100*(1-r),"boundary limit");
    print("p=",p,"  1-r=1e-",6*j,"  matrix error ",precision(err,5),"  ratio error ",precision(ep,5))
  );
  r=1.-1e-14;
  ell=if(p==3,5,3);
  res=weight(w,ell)*(1-x0^ell)*hasse(w,x0,p)*hasse(w^ell,x0^ell,p)*(K[1,2]*classic(x0^(ell*p),N)[1,1]-K[1,1]*classic(x0^(ell*p),N)[1,2]/ell);
  test(abs(res)>1e-7 && abs(weight(r*w,p)*phi(r*w,x0,ell,0,N)[1,2]-res)<1e-11,"foreign pole")
);
print("Legendre boundary checks passed")
}
