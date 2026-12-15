\\ gp -fq docs/check_legendre_analytic.gp
default(realprecision,80);
check(b,msg)=if(!b,error(msg));
step(s,x)=[1,s^2-1;(s^2-1)*x/(1+s)^2/(1-s^2*x),(1+(s^2-2*s)*x)/(1-s^2*x)];
orbit(s,x,p)={
  my(B=matid(2));
  for(j=0,p-1,B=step(s,s^(2*j)*x)*B);
  B
};
\\ The two columns below have rows y and delta y.
frame(s,x,N)={
  my(q=s^2,a=1,b=0,F=1,H=log(x),D=0,J=1,u,v,d);
  for(n=1,N,
    u=s^(2*n-1); v=q^n;
    a*=x*((1-u)/(1-v))^2;
    b+=2*(q-1)*(v/(1-v)-u/(1-u));
    d=(1-v)/(1-q);
    F+=a; H+=a*(log(x)+b);
    D+=a*d; J+=a*(d*(log(x)+b)+v)
  );
  [F,H;D,J]
};
classic(x)=hypergeom([1/2,1/2],[1],x);
truncperiod(n)=sum(k=0,n-1,binomial(2*k,k)^2*(-1/16)^k);
eulerder(x)=x*hypergeom([3/2,3/2],[2],x)/4;
{
x0=1/3;
P=[Pi*classic(x0),I*Pi*classic(1-x0);Pi*eulerder(x0),-I*Pi*x0/(1-x0)*eulerder(1-x0)];
change=[Pi,I*log(16);0,-I];
check(abs(matdet(P)+I*Pi/(1-x0))<1e-60,"classical Wronskian");
for(k=2,6,
  s=1.-10^(-k); q=s^2;
  M=frame(s,x0,180);
  B=frame(s,q*x0,180); B[,2]+=(q-1-log(q))*B[,1];
  check(norml2(B-step(s,x0)*M)<1e-115,"difference equation");
  check(abs(matdet(M)-1/(1-x0))<1e-58,"q-Wronskian");
  err=sqrt(norml2(M*change-P));
  print("1-s=10^-",k,"  period error ",precision(err,5));
  check(err<10^(-k)*10,"period limit")
);
E=ellinit([0,0,0,-1,0]);
check(elllocalred(E,2)[1..2]==[5,3],"type III at 2");
forprime(p=3,7,
  z=Mod(t,polcyclo(p,t));
  C=orbit(z,-1,p);
  check(trace(C)==2 && matdet(C)==1 && C!=matid(2),"unipotent curvature");
  check((C-matid(2))^2==0,"square-zero deviation");
  check(trace(orbit(-z,-1,p))==0,"wrong branch");
  a=-sum(j=0,p-1,kronecker(j^3-j,p));
  V=ellpadicfrobenius(E,p,12);
  if(p==5,
    for(m=1,4,
      alpha=truncperiod(5^m)/truncperiod(5^(m-1));
      check(valuation(alpha,5)==0 && valuation(alpha^2+2*alpha+5,5)>=m,"Dwork unit root");
      check(valuation(alpha-V[2,2],5)>=m,"ordinary crystalline eigenvalue");
      print("Dwork ratio mod 5^",m," = ",lift(alpha+O(5^m)))
    )
  );
  check(a==ellap(E,p) && valuation(trace(V)-a,p)>=6 && valuation(matdet(V)-p,p)>=6,"crystalline polynomial");
  print("p=",p,"  #E=",p+1-a,"  a_p=",a,"  Frobenius mod p^6 ",matrix(2,2,i,j,lift(V[i,j]+O(p^6))));
  h=(p-1)/2;
  R=sum(n=0,h,prod(j=1,n,((1-z^(2*j-1))/(1-z^(2*j)))^2)*x0^n);
  r=1.-1e-12; w=exp(2*Pi*I/p);
  L=subst(lift(R),t,w)*classic(x0^p);
  M=frame(r*w,x0,180);
  u=r*w; v=u^2;
  ap=prod(j=1,p,((1-u^(2*j-1))/(1-v^j))^2);
  bp=2*(v-1)*sum(j=1,p,v^j/(1-v^j)-u^(2*j-1)/(1-u^(2*j-1)));
  check(abs((1-r)*ap*bp+(w^2-1)/(4*p))<1e-9,"logarithmic residue");
  check(abs(M[1,1]-L)<1e-9,"radial regular column");
  check(abs((1-r)*M[1,2])>1e-10,"pole in second column")
);
print("Legendre checks passed")
}
