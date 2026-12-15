\\ Exact checks, independent of the complex radial approximation.
assertok(b,msg)=if(!b,error(msg))
coeffs(d,h,n,s)={
  my(a=1,b=0,f=1,g=0,q=s^d,xv='x);
  for(j=1,n,
    my(l=s^(d*(j-1)+h),r=s^(d*j-h),t=q^j);
    a*=((1-l)/(1-t))*((1-r)/(1-t));
    b+=(q-1)*(2*t/(1-t)-l/(1-l)-r/(1-r));
    f+=a*xv^j; g+=a*b*xv^j);
  return([f,g/(f+O(xv^(n+1)))])
}
classic(d,h,n)={
  my(a=h/d,b=1-a,u=1,v=0,f=1,g=0);
  for(j=1,n,u*=(j-1+a)*(j-1+b)/j^2;
    v+=1/(j-1+a)+1/(j-1+b)-2/j;
    f+=u*x^j;g+=u*v*x^j);
  return([f,g/(f+O(x^(n+1)))])
}
orbit(d,h,p)={
  my(n=12,t=lift(Mod(h,d)/p),s=1+u+O(u^65),dp=(s^(d*p)-1)/(s^d-1));
  my(a=coeffs(d,h,n,s),b=coeffs(d,t,n\p,s^p));
  my(r=a[2]-subst(b[2],x,x^p)/dp);
  for(j=1,n,for(k=0,1,
    my(z=polcoef(if(k,r,a[1]),j,x));
    assertok(serprec(z,u)>6,"precision");
    for(i=0,6,assertok(valuation(polcoef(z,i,u),p)>=0,[d,h,p,j,i]))));
}
sch(z)=deriv(deriv(deriv(z,x),x),x)/deriv(z,x)-3/2*(deriv(deriv(z,x),x)/deriv(z,x))^2
tatecase(d,c,w,j)={
  my(p=(1-2*x)/(x*(1-x)),a=1/d,r=(j^2-1968*j+2654208)/(2*j^2*(j-1728)^2));
  assertok(sch(j)+deriv(j,x)^2*r==-2*a*(1-a)/(x*(1-x))-deriv(p,x)-p^2/2,"Schwarzian");
  my(z=classic(d,1,24),t=(x/c)^w*exp(w*z[2]));
  my(e4=1+240*sum(k=1,24,sigma(k,3)*t^k));
  my(delta=t*prod(k=1,24,(1-t^k)^24));
  assertok(valuation(e4^3/delta-j,x)>=20,"Tate j");
  assertok(valuation(1+x*deriv(z[2],x)-1/((1-x)*z[1]^2),x)>=23,"connection");
}
run()={
  my(count=0);
  for(d=2,12,for(h=1,d\2,if(gcd(h,d)==1,forprime(p=2,7,if(d%p,orbit(d,h,p);count++)))));
  my(a=classic(5,1,4)[2],b=classic(5,2,4)[2]);
  assertok(polcoef(a,3)-polcoef(a,1)/3==-2308/46875,"wrong block");
  assertok(polcoef(a,3)-polcoef(b,1)/3==64/15625,"right block");
  tatecase(3,27,3,27*(9-8*x)^3/(x^3*(1-x)));
  tatecase(4,64,2,64*(4-3*x)^3/(x^2*(1-x)));
  tatecase(6,432,1,432/(x*(1-x)));
  print("PASS: ",count," orbit triples, wrong-block obstruction, three Schwarzian and Tate checks")
}
iferr(run(),E,print(E);quit(1))
quit(0)
