\\ gp -fq docs/check_shear_overlap.gp
check(ok,msg)=if(!ok,error(msg));
dd(q,p)=sum(j=0,p-1,q^j);
UU(h)=[1,h;0,1];
KK(q,p,c)=[1,dd(q,p)*c;0,dd(q,p)];
jet(q,p,g)=-(p-1)*g*(1+q)/(2*p);
cob(q,p,g)=-g*(1-1/dd(q,p));
\\ Native-only rational example in the note, defined first at generic q.
potential(q,p,l,g)=-g*((1-1/p-1/l)/(q-1)+1/(q^p-1)+1/(q^l-1));
native(q,p,l,g)=(q-1)*(potential(q,p,l,g)-potential(q^p,p,l,g));
\\ Truncated convergent p-adic conjugating shear.
hh(q,p,g,n)={
  my(z=q,H=-g);
  for(j=0,n-1,
    H+=(q-1)*(jet(z,p,g)-cob(z,p,g))/(z-1);
    z=z^p
  );
  H
};
\\ Solution frame in the cusp coordinates, including the divided row.
period(s,X,n)={
  my(q=s^2,F=1,G=0,Y=0,Z=1,a=1,b=0,v,w,d);
  for(j=1,n,
    v=s^(2*j-1);w=q^j;
    a*=X*((1-v)/(1-w))^2;
    b+=2*(q-1)*(w/(1-w)-v/(1-v));
    d=(1-w)/(1-q);
    F+=a;G+=a*b;Y+=a*d;Z+=a*(d*b+w)
  );
  [F,G;Y,Z]
};
{
forprime(p=3,7,
  l=if(p==3,5,3);
  z=Mod(t,polcyclo(p,t));
  defect=KK(z,p,jet(z,p,1))*KK(z^p,l,jet(z^p,l,1))-KK(z,l,jet(z,l,1))*KK(z^l,p,jet(z^l,p,1));
  check(defect==[0,1-l;0,0],"cyclotomic defect");
  check(subst(1-dd(t,p),t,z)==1,"coboundary at the divisor");
  a=native(t,p,l,1); b=native(t,l,p,1);
  check(gcd(denominator(a),polcyclo(p,t))==1 && gcd(denominator(b),polcyclo(l,t))==1,"native regularity");
  check(poldegree(gcd(denominator(a),polcyclo(l,t)))>0,"foreign pole");
  check(a-subst(a,t,t^l)/dd(t,l)==b-subst(b,t,t^p)/dd(t,p),"exact cocycle");
  w=1+u+O(u^5);
  check(valuation(cob(w,p,1)-jet(w,p,1),u)==2,"second jet distinction");
  check(polcoef(cob(w,p,1),2)==(p^2-1)/(12*p),"quadratic term");
  check(valuation(subst(a,t,w)-jet(w,p,1),u)>=2,"native jet");
  g=log(16+O(p^100)); s=1+p+O(p^100); q=s^2;
  H=hh(q,p,g,22); Hp=hh(q^p,p,g,22);
  T=UU(H)*KK(q,p,0)-KK(q,p,jet(q,p,g))*UU(Hp);
  check(valuation(T[1,2],p)>=20,"analytic conjugation");
  M=period(s,p,52); W=period(s^p,p^p,52);
  check(valuation(matdet(M)-1/(1-p),p)>=32,"Wronskian");
  A=[1,q-1;(q-1)*p/(1+s)^2/(1-q*p),(1+(q-2*s)*p)/(1-q*p)];
  shiftcheck=A*M*UU(H)-period(s,q*p,52)*UU(H)*UU(q-1);
  check(vecmin(vector(4,j,valuation(shiftcheck[1+(j-1)%2,1+(j>2)],p)))>=32,"shift overlap");
  P=M*KK(q,p,jet(q,p,g))*W^(-1);
  diff=P*W*UU(Hp)-M*UU(H)*KK(q,p,0);
  check(vecmin(vector(4,j,valuation(diff[1+(j-1)%2,1+(j>2)],p)))>=20,"lattice transition");
  print("p=",p,"  second-prime defect ",1-l,"  gauge residual valuation ",valuation(T[1,2],p))
);
print("Shear and overlap checks passed")
}
