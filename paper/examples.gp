\\ Read-only arithmetic checks for the examples in generic-jacobians.tex.
\\ Run with gp -q -f examples.gp from this directory.
assert_test(cond,msg) = {if(!cond,error(msg));}

check_row(n,q,s,t,z,j,roots)={
  my(x='x,B=Mod(1,q)*(x^n-1-(s*x+t)^n),P=B,hit=[],a=Mod(z,q),w,f);
  assert_test(isprime(q) && (q-1)%n==0,"residue prime");
  forprime(p=2,n,
    if(n%p==0,
      assert_test(valuation(q-1,p)>=valuation(n,p)+1+(p==2),"power at p dividing n")));
  assert_test(a^n==1 && sum(k=1,n-1,a^k==1)==0 && gcd(j,n)==1,"primitive");
  assert_test(poldegree(B)==n,"infinity");
  for(k=0,q-1,
    if(subst(B,x,k)==0,
      hit=concat(hit,k); w=Mod(k,q);
      assert_test(w*(s*w+t)!=0 && subst(deriv(B),x,k)!=0,"simple noncusp");
      f=prod(i=1,n-1,if(gcd(i,n)==1,((w-a^i)/(w-1))^lift(1/Mod(i,n)),1));
      assert_test(f^((q-1)/n)==a^j,"character");
      P=P\(x-k)));
  assert_test(hit==roots,"rational roots");
  if(n>=6,
    my(r=if(n==6,[63,60,22,34,12],[72,59,16,59,95,12]));
    assert_test(lift(Mod(x^(n-1),P))==Mod(1,q)*Polrev(r),"reduction vector");
    for(d=2,(n-1)\2,
      my(u=if(n==6,[46,4,19,65,52],if(d==2,[102,152,61,22,102,83],[86,109,140,149,160,195])));
      assert_test((Mod(x,P)^(q^d)-x)*Polrev(u)==1,"inverse")));
  print([n,q,s,t,z,j,hit,lift(P)]);
}

check_row(3,19,3,2,7,2,[14])
check_row(4,97,3,4,22,3,[4])
check_row(5,151,2,1,8,1,[99,113])
check_row(6,73,-2,5,9,5,[38])
check_row(7,197,-1,2,36,6,[192])
quit()
