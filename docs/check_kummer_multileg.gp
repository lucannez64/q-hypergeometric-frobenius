\\ gp -fq docs/check_kummer_multileg.gp
default(realprecision,80);
check(b,msg)=if(!b,error(msg));
dd(q,p)=sum(j=0,p-1,q^j);
UU(h)=[1,h;0,1];
FF(p)=[1,0;0,p];
cc(q,p,g)=-(p-1)*g*(q+1)/(2*p);
KK(q,p,g)=[1,dd(q,p)*cc(q,p,g);0,dd(q,p)];
hh(q,p,g,n)={
  my(z=q,H=-g);
  for(j=1,n,H+=(q-1)*(cc(z,p,g)+g*(1-1/dd(z,p)))/(z-1);z=z^p);
  H
};
BB(q,p,g,n)=UU(hh(q,p,g,n))*[1,0;0,log(q)/(q-1)];
good(M,p,k)=vecmin(vector(4,j,valuation(M[1+(j-1)%2,1+(j>2)],p)))>=k;
tw(a)=[1,-log(a);0,2*Pi*I];
rho(x,k)=[1,k/x;0,1/x];
period(t,u)=[1,-u;0,t];
{
check(rho(x,k)*rho(y,j)==rho(x*y,k+x*j),"Kummer cocycle");
check(rho(x,k)*period(x*t,u+k*t)==period(t,u),"Galois period invariance");
check(rho(x,k)*UU(-(u+k*t-r)/(x*t))==UU(-(u-r)/t)*[1,0;0,1/x],"Rees descent");
check(UU(j)*period(t,u+j*t)==period(t,u),"root independence");
for(i=1,2,
  a=if(i==1,2,16);
  P=tw(a); L=P[,2]; R=conj(L);
  check(abs(matdet(Mat([L,R]))-4*Pi*I*log(a))<1e-68,"opposed Hodge lines");
  check(norml2([1,0;0,-1]*P-conj(P))<1e-135,"real equivariance");
  check(abs(log(a)-valuation(a,2)*log(2))<1e-70,"product formula");
  forprime(p=2,7,
    n=valuation(a,p); g=log(a/p^n+O(p^130));
    Mon=[0,n;0,0]; F=FF(p);
    check(Mon*F==p*F*Mon,"monodromy");
    check(good(KK(1,p,g)*UU(-g)-UU(-g)*F,p,90),"cusp");
    check(valuation(g-valuation(a,2)*log(2/2^valuation(2,p)+O(p^130)),p)>=100,"multiplicativity");
    q=1+p^3+O(p^140);
    check(good(KK(q,p,g)*BB(q^p,p,g,35)-BB(q,p,g,35)*F,p,26),"Frobenius descent");
    for(k=1,3,
      m=p^k; z=Mod(t,polcyclo(m,t));
      check(dd(z,m)==0 && subst(deriv(dd(t,m),t),t,z)!=0,"simple zero");
      C=matid(2);
      for(j=0,k-1,C=C*KK(z^(p^j),p,1));
      check(C==[1,0;0,0],"iterate on the leg");
      T=1+O(x^3); Q=z+x+O(x^3);
      H=-T;
      forstep(j=k-1,0,-1,H=cc(Q^(p^j),p,1)+H/dd(Q^(p^j),p));
      check(valuation(H,x)==-1 && polcoef((Q^m-1)*H,0,x)==1-z,"principal part");
      check(polcoef(H*log(Q/z)/(Q-1),0,x)==-1/m,"cleared value");
      B0=C*UU(-g)*[1,0;0,1/m];
      check(valuation((B0*[g/m,1]~)[1],p)>=90,"kernel");
      check(valuation((m*F^(-k)*[g/m,1]~- [g,1]~)[1],p)>=90,"inverse transport");
      check(valuation(B0[1,2]+g/m,p)>=90,"cleared pole")
    );
    print("a=",a,", p=",p,", v=",n,", log mod p^8=",lift(g+O(p^8)))
  )
);
forprime(p=3,5,
  l=if(p==3,5,3); z=Mod(t,polcyclo(p,t));
  check(KK(z,p,1)*KK(2,l,1)-KK(2,l,1)*KK(z,p,1)==[0,dd(2,l)*cc(2,l,1);0,0],"separate variables");
  check(KK(z,p,1)*KK(z^p,l,1)-KK(z,l,1)*KK(z^l,p,1)==[0,1-l;0,0],"shared variable");
  A=UU(2)*[t,0;0,1]*UU(-2); B=UU(3)*[t-1,0;0,1]*UU(-3);
  check(matdet(A)==t && matdet(B)==t-1 && A*B!=B*A,"disjoint supports vs matrices");
  check(matdet(Mod(1,t)*B)!=0 && matdet(Mod(1,t-1)*A)!=0,"disjoint restrictions")
);
print("Kummer multileg checks passed")
}
