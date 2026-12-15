\\ gp -fq docs/check_hypergeometric_cusps.gp
default(realprecision,72);
verify(b,msg)=if(!b,error(msg));
\\ Direct finite approximants to Asakura-Hagihara (2.1).
psum(a,p,e)={
  my(m=p^e,n=lift(Mod(numerator(a),m)/denominator(a)),z=Mod(0,m));
  for(j=1,n-1,if(j%p,z+=1/Mod(j,m)));
  z
};
\\ Exact leading factors for a radial root of order m, q=s^D.
blocks(D,m,z,K)={
  my(a=1/D,b=1-a,u,v,w,L=1,B=0,zeros=0,k,l,A0,B0,R,t0);
  for(n=1,K*m+m-1,
    u=D*(n-1)+1; v=D*n-1; w=D*n;
    for(i=1,2,
      t0=if(i==1,u,v);
      if(t0%m,L*=1-z^t0,L*=t0; zeros++; B+=D*m/t0)
    );
    if(w%m,L/=(1-z^w)^2,L/=w^2; zeros-=2; B-=2*D*m/w);
    k=n\m;l=n%m;
    A0=prod(j=1,k,(j-1+a)*(j-1+b)/j^2);
    B0=sum(j=1,k,1/(j-1+a)+1/(j-1+b)-2/j);
    R=prod(j=1,l,(1-z^(D*(j-1)+1))*(1-z^(D*j-1))/(1-z^(D*j))^2);
    verify(zeros>=0 && if(zeros,0,L)==A0*R,"regular column");
    verify(if(zeros,0,L*B)==A0*R*B0,"regularized log column")
  )
};
\\ Truncated fundamental matrix for the radial checks.
frame(D,s,x,N)={
  my(q=s^D,u,v,w,a=1,b=0,F=1,G=0,Y=0,Z=1,jq);
  for(n=1,N,
    u=s^(D*n-D+1);v=s^(D*n-1);w=s^(D*n);
    a*=(1-u)*(1-v)/(1-w)^2;
    b+=(q-1)*(2*w/(1-w)-u/(1-u)-v/(1-v));
    jq=(1-w)/(1-q);
    F+=a*x^n; G+=a*b*x^n; Y+=a*jq*x^n; Z+=a*(jq*b+w)*x^n
  );
  [F,G;Y,Z]
};
{
Ds=[2,3,4,6]; Cs=[16,27,64,432];
for(i=1,4,
  D=Ds[i]; a=1/D; C=Cs[i];
  verify(abs(2*psi(1)-psi(a)-psi(1-a)-log(C))<1e-60,"real cusp");
  forprime(p=3,7,if(D%p,
    c=-(p-1)*log(C+O(p^13))/p;
    verify(psum(a,p,6)+psum(1-a,p,6)==Mod(lift(c+O(p^6)),p^6),"p-adic shear");
    if(D==2,
      eps=(-1)^((p-1)/2);
      print("p=",p,"  c mod p^8 = ",lift(c+O(p^8)),"  upper right mod p^9 = ",lift(eps*p*c+O(p^9)));
      A0=[p,0;p*c,1]; B=[1/2,0;0,0];
      A1=[p*(p-1)/2,0;p*(p-1)/2*c+p*c/2,0];
      verify(p*A0*B==B*A0+A1,"first jet")
    )
  ));
  for(m=3,15,if(m%2 && gcd(D,m)==1,
    blocks(D,m,Mod(t,polcyclo(m,t)),5)
  ));
  if(D%3==0,
    zz=Mod(t,polcyclo(3,t));
    verify((1-zz)*(1-zz^(D-1))!=0 && 1-zz^D==0,"excluded lift")
  );
  verify(sum(i=0,4,t^(D*i))*sum(i=0,6,t^(5*D*i))==sum(i=0,6,t^(D*i))*sum(i=0,4,t^(7*D*i)),"5 and 7 commute in the new frame");
  for(j=1,3,
    m=[5,7,35][j]; z=exp(2*Pi*I/m); s=z*(1.-1e-22);
    q=s^D; d=(1-q^5)/(1-q); dm=(1-q^m)/(1-q);
    X=x+O(x^(m+1));
    M=frame(D,s,X,m); W=frame(D,s^5,X^5,m\5);
    P=M*[1,0;0,d]*W^(-1);
    verify(valuation(matdet(P)-d*(1-X^5)/(1-X),x)>m || vecmax(vector(m+1,k,abs(polcoef(matdet(P)-d*(1-X^5)/(1-X),k-1))))<1e-20,"determinant");
    B0=1-2*a*(1-a);
    verify(abs(dm*polcoef(M[1,2],m)-B0)<1e-16,"first singular coefficient");
    if(m%5,
      verify(abs(dm*polcoef(P[1,2],m)-d*B0)<1e-16,"foreign pole"),
      verify(abs(polcoef(P[1,2],m))<1e4,"native cancellation")
    );
    verify(abs(polcoef((M^(-1)*P*W)[1,2],m))<1e-25,"simultaneous gauge")
  );
  print("D=",D,"  cusp, block and transport checks passed")
);
\\ Tate nome from inverse j, independently of the digamma calculation.
jinv=x^2*(1-x)^2/(256*(1-x+x^2)^3)+O(x^10);
T=serreverse(1/ellj(x+O(x^11)));
verify(subst(T,x,jinv)==x^2/256+O(x^3),"Tate leading coefficient");
print("Hypergeometric cusp checks passed")
}
