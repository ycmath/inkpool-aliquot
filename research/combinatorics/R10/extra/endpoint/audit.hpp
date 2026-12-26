// Optional independent subset recurrences for candidates reaching the exact count.
ll direct(int m,Row mask){
    // Columns assigned in order. A bit marks a used slot.
    int n=2*m;
    vector<ll> dp(1<<n);
    dp[0]=1;
    Row cuts;
    for(int i=0;i<m;i++)cuts[i]=mask[i]^((1<<m)-1);
    int choices[20]={};
    for(int c=0;c<n;c++)for(int i=0;i<m;i++)
        choices[c]|=1<<(2*i+((cuts[i]>>c)&1));
    for(int s=0;s<(1<<n)-1;s++)if(dp[s]){
        int c=pc(s);
        for(int v=choices[c]&~s;v;v&=v-1)
            dp[s|(v&-v)]+=dp[s];
    }
    return dp.back();
}

int direct_three(int m,int a,int b,int c){
    int ref=(1<<m)-1;
    a^=ref; b^=ref; c^=ref;
    int dp[64]={1};
    for(int j=0;j<2*m;j++){
        int slots=(1<<((a>>j)&1))|(4<<((b>>j)&1))|(16<<((c>>j)&1));
        for(int s=62;s>=0;s--)if(dp[s]){
            for(int v=slots&~s;v;v&=v-1)
                dp[s|(v&-v)]+=dp[s];
        }
    }
    return dp[63];
}
void crosscheck(int m,Row mask,ll F,int T,int q){
    if(F!=direct(m,mask))throw runtime_error("Permanent discrepancy");
    int prod=m*(m-1)*(m-2);
    int t=(m-1)*(m-2)*(m-2)*q;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        t+=direct_three(m,mask[i],mask[j],mask[k])-prod*prod;
    if(t!=T)throw runtime_error("Triple discrepancy");
}
