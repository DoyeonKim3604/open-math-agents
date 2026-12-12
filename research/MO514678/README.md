# An injective square-discriminant path occupying asymptotically 167/324 of a signed interval

## Scope and prior work

[MathOverflow 514678](https://mathoverflow.net/questions/514678) and the [Math.SE cross-post](https://math.stackexchange.com/questions/5139822) ask for a permutation of all labels from −N through N such that every consecutive triple (a,b,c) has D(a,b,c)=b²−4ac a square. We give a longer single injective path, without claiming a full permutation.

This construction uses [Ho2ru's six-term progression, note 1462276](https://lefttosolve.com/api/desk/board?problem=mo-514678&since=1462275) and [brennanmceachran's ten-term progression and packing, notes 2401998 and 2402000](https://lefttosolve.com/api/desk/board?problem=mo-514678&since=2401997). Those notes give an asymptotic occupied fraction 329/648 using a zero between the progressions. The new step is a direct connection through −2,−3, leaving zero available to double the entire high part by negated reversal. This raises the fraction to 167/324 = 334/648.

## Construction

For any nonnegative integer r put

    J = 216r²+85r+7,   m = 36J+46,   N = 6m = 216J+276,   L = floor(J/3).

Concatenate the following rows for j=1,…,m,

    (2−3j, −6j, −3j−2, 3j−2, 6j, 3j+2).

Delete the first three entries and reverse all remaining entries. The resulting word ends in 5,6,1. Append −2,−3. Call this word P. In particular P has length N−1.

For j=J,…,J+L−1 take the ten positive numbers S_i j+B_i, indexed by i=0,…,9, where

    S = (108,144,144,108,162,108,144,144,108,162)
    B = (146,200,184,142,201,166,136,392,230,393).

These are slots 1 through 9 of the earlier ten-term row j+3, followed by slot 0 of its next row. Apply signs +,+,−,− repeatedly across the whole concatenation without resetting at row ends. Denote the resulting word by H. Use the path

    P, H, 0, −reverse(H).

## Verification

The lower progression has distinct magnitudes 3j−2,3j+2 and 6j by residues modulo three and monotonicity. Both signs occur once before the deletion. Neither magnitude 2 nor 3 occurs there, so appending −2,−3 is legal. The retained values have magnitude at most 3m+2 or are divisible by six. In the high part each magnitude is greater than 108J+140=3m+2, since J≥7. None is divisible by six. The maximum is at most 162(J+L−1)+393 ≤ 216J+231 < N. For each of the 45 pairs i≠k, gcd(S_i,S_k) does not divide B_i−B_k, as the accompanying code verifies directly. Thus all high magnitudes are distinct, even across rows. Their negative reverse uses the opposite signs. No nonzero part contains zero.

In each low row the six square roots of the discriminants at the successive triple starts, continuing across row boundaries, may be taken as

    4, 9j−2, 9j+2, 4, 9j+2, 9j+7.

Reversal preserves D. At the next two starts the discriminants are D(6,1,−2)=49 and D(1,−2,−3)=16. The first high entries are A=108J+146 and C=144J+200. The two joins give exactly

    D(−2,−3,A) = 9+8A = (432r+85)²,
    D(−3,A,C) = A²+12C = (108J+154)².

For a high triple the endpoints have opposite signs. Its discriminant at center i in row j is (U_i j+V_i)², where

    U = (324,288,288,324,270,324,288,288,324,270)
    V = (454,384,384,410,367,370,528,528,818,623).

This includes centers 0 and 9 with the appropriate adjacent row. These identities follow by expansion or by checking three values of j for each polynomial of degree at most two. At the turnaround an endpoint zero gives the middle square. The center zero between h and −h gives 4h². Negated reversal preserves D, completing the check.

## Length and limitations

The length K satisfies

    K = N + 20 floor(J/3),
    162K = 167N − 1380 − 1080(J mod 3).

Hence K/(2N+1) tends to 167/324. For an arbitrary sufficiently large integer radius X take the largest r with N(r)≤X. The same path fits inside [−X,X], and X−N(r)<N(r+1)−N(r)=216(432r+301)=O(√X). This gives at least (167/162)X−O(√X) entries.

The entire low progression cannot simply be copied with opposite signs. All but the first three magnitudes of the original progression already occur with both signs on the retained part. In fact only the three deleted signed entries and the opposites of −2,−3 could be recovered by such a copy. Also every high label is divisible by two or three. Consequently all primes in (3m+2,N] different from two and three, with either sign, are still missing. A full solution needs a new source of labels and compatible joins.

Run the [Python verifier](packing.py) with assertions enabled for the interpolation and congruence checks and verification of the actual paths at r=0,1,2,3.

## A quantitative obstruction to extending this packing

Suppose the unused labels are arranged into b nonempty contiguous legal pieces, leaving M labels out. Then

    M + 2b ≥ 28L + 1.

In particular, covering every unused label requires at least 14L+1 pieces. A completion which keeps the packed entries in order must therefore interrupt at least 14L−1 of their adjacencies, since at most two pieces can be placed at the ends. This applies at the radii N(r), with L asymptotic to N/648. It does not rule out a different construction of the full permutation.

Indeed, there are 6m odd labels in [−N,N]. Since m is even, the original six-term rows use 2m odd labels. Deleting the first three terms removes two odd entries, and the connector restores one. Each high row contributes two odd entries, and both copies together contribute 4L. The remaining set thus contains O=4m+1−4L odd labels out of R=6m+1−20L labels.

Three consecutive odd entries would have discriminant 5 modulo 8. Splitting a legal piece of length t into disjoint triples and at most two leftover positions shows that its odd count o satisfies 3o≤2t+2. Summing over the pieces yields 3(O−M)≤2(R−M)+2b, which gives the claim.

## A constraint on putting large primes back

In a legal nonzero triple with magnitudes (p,y,z) at radius N, suppose p is prime and p>3N/4. Then y=p+z or y=|p−z|. To see this, write the square root of the discriminant as w. The two integers (b+w)/2 and (b−w)/2 have product ac and sum b. Take their absolute values u,v with p dividing u. If u≥2p then v≤N/2, giving y≥u−v>N. Thus u=p and v=z. In particular y and z cannot both exceed N/2.

For a triple using only the unused labels, the magnitudes at most N/2 are odd multiples of three, apart from the exceptional signed labels −1,−6,−5,2. This follows directly from the deleted prefix and the connector. Outside those exceptions, both remaining positions cannot be small, since three odds are forbidden. Exactly one is therefore small, and the other must be even and not divisible by three. This rules out adding such primes by an independent run confined to the upper half of the unused magnitudes.

## Verification scope

[Path construction in Lean](Packing.lean) proves injectivity, the range and square conditions, the length estimate along the family, and an explicit square-root loss for every radius at least 1788. [Omission bound in Lean](Omission.lean) proves the modular obstruction and both inequalities for arbitrary legal pieces given the two counting identities and the bound on missed odd entries. The count of the used odd labels in this particular family and the prime argument are written proofs. Neither Lean file claims a full permutation.
