/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Kernel-Verified Prime-Counting Lower Bounds up to 12,467

Certifies `Nat.primeCounting n ≥ k` at all checkpoints required by the small-`z` bootstrap
in `LowerBound.lean` (`[100, 15000]`), using purely kernel-checked trial division by the
30 primes `≤ 113` (`0` `native_decide`, `0` `sorry`, `0` custom axioms).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Erdos320Proofs

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (hlt : p < 114) : p ∈ smallPrimes := by
  have h2 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0) := by
    by_cases h2 : p % 2 = 0
    · left; exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2) |>.symm
    by_cases h3 : p % 3 = 0
    · right; left; exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3) |>.symm
    by_cases h5 : p % 5 = 0
    · right; right; left; exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h5) |>.symm
    by_cases h7 : p % 7 = 0
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h7) |>.symm
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3, h5, h7⟩)))
  rcases h2 with rfl | rfl | rfl | rfl | ⟨h2, h3, h5, h7⟩
  · decide
  · decide
  · decide
  · decide
  · have hchk : ∀ q ∈ List.range 114,
        (decide (2 ≤ q ∧ q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q % 7 ≠ 0) → decide (q ∈ smallPrimes)) := by
      have h : (List.range 114).all (fun q =>
          !(decide (2 ≤ q) && decide (q % 2 ≠ 0) && decide (q % 3 ≠ 0) && decide (q % 5 ≠ 0) && decide (q % 7 ≠ 0)) ||
          decide (q ∈ smallPrimes)) = true := by decide
      intro q hq hcond
      have hq' := List.all_eq_true.mp h q hq
      have h' := of_decide_eq_true hcond
      simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2] at hq'
      exact decide_eq_true hq'
    exact of_decide_eq_true (hchk p (List.mem_range.mpr hlt) (decide_eq_true ⟨hp.two_le, h2, h3, h5, h7⟩))

def isPrimeTrial (n : ℕ) : Bool :=
  2 ≤ n && n < 12996 && smallPrimes.all (fun q => decide (n ≤ q) || decide (n < q * q) || decide (n % q ≠ 0))

lemma prime_of_isPrimeTrial {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  simp only [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnp
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hmf_lt : n.minFac < 114 := by nlinarith
  have hmf_mem : n.minFac ∈ smallPrimes := prime_mem_smallPrimes (Nat.minFac_prime (by omega)) hmf_lt
  have hmf_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmf_ne : n.minFac ≠ n := fun heq => hnp (heq ▸ Nat.minFac_prime (by omega))
  have hdiv : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases hall n.minFac hmf_mem with (hle | hgt) | hnd
  · omega
  · omega
  · exact hnd hdiv

/-- Strict monotonicity boolean checker (`O(n)` kernel evaluation). -/
def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

lemma pairwise_lt_of_isStrictInc : ∀ {l : List ℕ}, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictInc h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx')

def checkPrimeChunk (l : List ℕ) : Bool :=
  isStrictInc l && l.all isPrimeTrial

lemma primeCounting_ge_of_list {l : List ℕ} {n k : ℕ}
    (hpw : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, p.Prime)
    (hbd : ∀ p ∈ l, p ≤ n) (hlen : k ≤ l.length) : k ≤ Nat.primeCounting n := by
  have hnd : l.Nodup := hpw.imp (fun h => h.ne)
  have hsub : l.toFinset ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd p hp; omega), hpr p hp⟩
  have hcard : l.length ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact hlen.trans hcard

lemma primeCounting_ge_of_take {l : List ℕ} {n k : ℕ}
    (hpw : l.Pairwise (· < ·)) (hpr : ∀ p ∈ l, p.Prime)
    (hlen : k ≤ l.length) (hnth : ∀ h : k - 1 < l.length, l[k - 1] ≤ n) (hk : 1 ≤ k) :
    k ≤ Nat.primeCounting n := by
  exact primeCounting_ge_of_list (l := l.take k) (n := n) (k := k)
    hpw.take
    (fun p hp => hpr p (List.mem_of_mem_take hp))
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hlen_t : (l.take k).length = k := List.length_take_of_le hlen
      have hil : i < l.length := by omega
      have hkl : k - 1 < l.length := by omega
      have hle : l[i] ≤ l[k - 1] := by
        by_cases heq : i = k - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hpw i (k - 1) hil hkl (by omega)).le
      have hge : l[i] ≤ n := hle.trans (hnth hkl)
      simpa [List.getElem_take] using hge)
    (by simp [List.length_take_of_le hlen])

private lemma pairwise_lt_append {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hcross : (match l₁.getLast?, l₂.head? with
      | some a, some b => decide (a < b)
      | _, _ => true) = true) :
    (l₁ ++ l₂).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  cases hlast : l₁.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp hlast; subst this; simp at hx
  | some a =>
    cases hhead : l₂.head? with
    | none =>
      have := List.head?_eq_none_iff.mp hhead; subst this; simp at hy
    | some b =>
      have hab : a < b := by simpa [hlast, hhead] using hcross
      have hxa : x ≤ a := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hlen1 : 0 < l₁.length := by omega
        have hlast_eq : a = l₁[l₁.length - 1]'(by omega) := by
          rw [List.getLast?_eq_getElem?] at hlast
          simp [show l₁.length - 1 < l₁.length by omega] at hlast; exact hlast.symm
        rw [hlast_eq]
        by_cases heq : i = l₁.length - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h1 i (l₁.length - 1) hi (by omega) (by omega)).le
      have hby : b ≤ y := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hhead_eq : b = l₂[0]'(by omega) := by
          rw [List.head?_eq_getElem?] at hhead
          simp [show 0 < l₂.length by omega] at hhead; exact hhead.symm
        rw [hhead_eq]
        by_cases heq : j = 0
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp h2 0 j (by omega) hj (by omega)).le
      exact lt_of_le_of_lt hxa (lt_of_lt_of_le hab hby)

def pChunk0 : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

lemma pChunk0_ok : checkPrimeChunk pChunk0 = true := by decide

def pChunk1 : List ℕ :=
  [
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
    641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
    739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
    1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
    1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

lemma pChunk1_ok : checkPrimeChunk pChunk1 = true := by decide

def pChunk2 : List ℕ :=
  [
    1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
    1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
    1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
    1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
    1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
    1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
    1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

lemma pChunk2_ok : checkPrimeChunk pChunk2 = true := by decide

def pChunk3 : List ℕ :=
  [
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
    2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
    2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
    2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
    2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
    2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
    2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

lemma pChunk3_ok : checkPrimeChunk pChunk3 = true := by decide

def pChunk4 : List ℕ :=
  [
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999,
    3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
    3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
    3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371,
    3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
    3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571]

lemma pChunk4_ok : checkPrimeChunk pChunk4 = true := by decide

def pChunk5 : List ℕ :=
  [
    3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
    3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
    3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
    3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
    4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201,
    4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
    4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409]

lemma pChunk5_ok : checkPrimeChunk pChunk5 = true := by decide

def pChunk6 : List ℕ :=
  [
    4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
    4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
    4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
    4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
    4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039,
    5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179,
    5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]

lemma pChunk6_ok : checkPrimeChunk pChunk6 = true := by decide

def pChunk7 : List ℕ :=
  [
    5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
    5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
    5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
    5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
    5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881,
    5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053,
    6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]

lemma pChunk7_ok : checkPrimeChunk pChunk7 = true := by decide

def pChunk8 : List ℕ :=
  [
    6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269,
    6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367,
    6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547,
    6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673,
    6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793,
    6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917,
    6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]

lemma pChunk8_ok : checkPrimeChunk pChunk8 = true := by decide

def pChunk9 : List ℕ :=
  [
    7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
    7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297,
    7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
    7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
    7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687,
    7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
    7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]

lemma pChunk9_ok : checkPrimeChunk pChunk9 = true := by decide

def pChunk10 : List ℕ :=
  [
    7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081,
    8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219,
    8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329,
    8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501,
    8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629,
    8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741,
    8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]

lemma pChunk10_ok : checkPrimeChunk pChunk10 = true := by decide

def pChunk11 : List ℕ :=
  [
    8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969,
    8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109,
    9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239,
    9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377,
    9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479,
    9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631,
    9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733]

lemma pChunk11_ok : checkPrimeChunk pChunk11 = true := by decide

def pChunk12 : List ℕ :=
  [
    9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
    9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007,
    10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
    10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271,
    10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427,
    10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567,
    10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657]

lemma pChunk12_ok : checkPrimeChunk pChunk12 = true := by decide

def pChunk13 : List ℕ :=
  [
    10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
    10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949,
    10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
    11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251,
    11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393,
    11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527,
    11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657]

lemma pChunk13_ok : checkPrimeChunk pChunk13 = true := by decide

def pChunk14 : List ℕ :=
  [
    11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807,
    11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933,
    11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071,
    12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211,
    12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347,
    12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487,
    12491, 12497]

lemma pChunk14_ok : checkPrimeChunk pChunk14 = true := by decide

def allPrimes15 : List ℕ :=
  pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++
  pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++
  pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14

private lemma pChunk_hl :    pChunk0.getLast? = some 541 ∧ pChunk1.head? = some 547 ∧
    pChunk1.getLast? = some 1223 ∧ pChunk2.head? = some 1229 ∧
    pChunk2.getLast? = some 1987 ∧ pChunk3.head? = some 1993 ∧
    pChunk3.getLast? = some 2741 ∧ pChunk4.head? = some 2749 ∧
    pChunk4.getLast? = some 3571 ∧ pChunk5.head? = some 3581 ∧
    pChunk5.getLast? = some 4409 ∧ pChunk6.head? = some 4421 ∧
    pChunk6.getLast? = some 5279 ∧ pChunk7.head? = some 5281 ∧
    pChunk7.getLast? = some 6133 ∧ pChunk8.head? = some 6143 ∧
    pChunk8.getLast? = some 6997 ∧ pChunk9.head? = some 7001 ∧
    pChunk9.getLast? = some 7919 ∧ pChunk10.head? = some 7927 ∧
    pChunk10.getLast? = some 8831 ∧ pChunk11.head? = some 8837 ∧
    pChunk11.getLast? = some 9733 ∧ pChunk12.head? = some 9739 ∧
    pChunk12.getLast? = some 10657 ∧ pChunk13.head? = some 10663 ∧
    pChunk13.getLast? = some 11657 ∧ pChunk14.head? = some 11677 := by decide

private lemma pChunk_ne :    pChunk0 ≠ [] ∧ pChunk1 ≠ [] ∧ pChunk2 ≠ [] ∧ pChunk3 ≠ [] ∧ pChunk4 ≠ [] ∧ pChunk5 ≠ [] ∧ pChunk6 ≠ [] ∧ pChunk7 ≠ [] ∧ pChunk8 ≠ [] ∧ pChunk9 ≠ [] ∧ pChunk10 ≠ [] ∧ pChunk11 ≠ [] ∧ pChunk12 ≠ [] ∧ pChunk13 ≠ [] ∧ pChunk14 ≠ [] := by decide

private lemma pChunk_len :    pChunk0.length = 100 ∧ pChunk1.length = 100 ∧ pChunk2.length = 100 ∧ pChunk3.length = 100 ∧ pChunk4.length = 100 ∧ pChunk5.length = 100 ∧ pChunk6.length = 100 ∧ pChunk7.length = 100 ∧ pChunk8.length = 100 ∧ pChunk9.length = 100 ∧ pChunk10.length = 100 ∧ pChunk11.length = 100 ∧ pChunk12.length = 100 ∧ pChunk13.length = 100 ∧ pChunk14.length = 92 := by decide

private lemma allPrimes15_pw : allPrimes15.Pairwise (· < ·) := by
  obtain ⟨hl0, hh1, hl1, hh2, hl2, hh3, hl3, hh4, hl4, hh5, hl5, hh6, hl6, hh7, hl7, hh8, hl8, hh9, hl9, hh10, hl10, hh11, hl11, hh12, hl12, hh13, hl13, hh14⟩ := pChunk_hl
  obtain ⟨hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, hne11, hne12, hne13, hne14⟩ := pChunk_ne
  unfold allPrimes15
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk14_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne13, hl13, hh14]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk13_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne12, hl12, hh13]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk12_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne11, hl11, hh12]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk11_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne10, hl10, hh11]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk10_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne9, hl9, hh10]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk9_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne8, hl8, hh9]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk8_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne7, hl7, hh8]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk7_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne6, hl6, hh7]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk6_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne5, hl5, hh6]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk5_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne4, hl4, hh5]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk4_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne3, hl3, hh4]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk3_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne2, hl2, hh3]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk2_ok).1) (by simp only [List.getLast?_append_of_ne_nil _ hne1, hl1, hh2]; decide)
  refine pairwise_lt_append ?_ (pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk1_ok).1) (by simp only [hl0, hh1]; decide)
  exact pairwise_lt_of_isStrictInc (Bool.and_eq_true _ _ |>.mp pChunk0_ok).1

private lemma allPrimes15_prime : ∀ p ∈ allPrimes15, p.Prime := by
  intro p hp
  unfold allPrimes15 at hp
  simp only [List.mem_append] at hp
  have hchk : ∀ {l : List ℕ}, checkPrimeChunk l = true → ∀ q ∈ l, q.Prime := fun hc q hq =>
    prime_of_isPrimeTrial (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hc).2 q hq)
  rcases hp with (((((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · exact hchk pChunk0_ok p hp
  · exact hchk pChunk1_ok p hp
  · exact hchk pChunk2_ok p hp
  · exact hchk pChunk3_ok p hp
  · exact hchk pChunk4_ok p hp
  · exact hchk pChunk5_ok p hp
  · exact hchk pChunk6_ok p hp
  · exact hchk pChunk7_ok p hp
  · exact hchk pChunk8_ok p hp
  · exact hchk pChunk9_ok p hp
  · exact hchk pChunk10_ok p hp
  · exact hchk pChunk11_ok p hp
  · exact hchk pChunk12_ok p hp
  · exact hchk pChunk13_ok p hp
  · exact hchk pChunk14_ok p hp

lemma allPrimes15_length : allPrimes15.length = 1492 := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := pChunk_len
  simp only [allPrimes15, List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14]

/-- Prove `k ≤ Nat.primeCounting n` directly from `allPrimes15[k - 1] ≤ n`. -/
lemma pi_ge_of_cert (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 1492)
    (hnth : allPrimes15[k - 1]'(by rw [allPrimes15_length]; omega) ≤ n) :
    k ≤ Nat.primeCounting n :=
  primeCounting_ge_of_take allPrimes15_pw allPrimes15_prime (by rw [allPrimes15_length]; omega)
    (fun _ => hnth) hk

end Erdos320Proofs
