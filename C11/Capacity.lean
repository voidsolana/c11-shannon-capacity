import C11.Final
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Shannon's disjoint-union step and the bound.

`final` gives `M` words of 71 pool blocks, pairwise apart. Joining copies gives such sets of every length `k` with at
least `T^k / T^71` words, `T ≤ M^(1/71)`. The 12 blocks of `OUT` are not in the pool and are apart from every pool block
and from each other. Words on `N` blocks that put a pool word on a set `K` of places and an `OUT` block on every other
place are pairwise apart, so there are at least `(T + 12)^N / T^71` of them. Hence `T + 12 ≤ Θ(C₁₁)^3`. -/

set_option maxRecDepth 10000

namespace C11

/-! ### The capacity of the 11-cycle -/

/-- Equal or neighbours in the 11-cycle. -/
def adjC11 (a b : Fin 11) : Prop := a = b ∨ (a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val

instance (a b : Fin 11) : Decidable (adjC11 a b) := by unfold adjC11; infer_instance

/-- `adjC11` is Mathlib's cycle graph on 11 vertices, with equality added. -/
theorem adjC11_iff (a b : Fin 11) : adjC11 a b ↔ a = b ∨ (SimpleGraph.cycleGraph 11).Adj a b := by
  revert a b; decide

theorem adjC11_refl (a : Fin 11) : adjC11 a a := Or.inl rfl

/-- Adjacency in the `n`-fold strong product of the 11-cycle. -/
def StrongAdj {n : ℕ} (u v : Fin n → Fin 11) : Prop := u ≠ v ∧ ∀ i, adjC11 (u i) (v i)

def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 11)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

/-- The independence number of the `n`-fold strong product. -/
noncomputable def maxIndepSet (n : ℕ) : ℕ := sSup {k | ∃ S : Finset (Fin n → Fin 11), IsIndepSet n S ∧ S.card = k}

/-- Shannon capacity of the 11-cycle: the supremum over `n ≥ 1` of the `n`-th root of `maxIndepSet n`. -/
noncomputable def shannonCapacityC11 : ℝ := ⨆ n : ℕ+, (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)

theorem card_le_pow {n : ℕ} (S : Finset (Fin n → Fin 11)) : S.card ≤ 11 ^ n := by
  calc S.card ≤ Fintype.card (Fin n → Fin 11) := Finset.card_le_univ S
    _ = 11 ^ n := by simp

theorem maxIndepSet_le_pow (n : ℕ) : maxIndepSet n ≤ 11 ^ n := by
  refine csSup_le ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩ ?_
  rintro k ⟨S, _, rfl⟩
  exact card_le_pow S

theorem card_le_maxIndepSet {n : ℕ} {S : Finset (Fin n → Fin 11)} (hS : IsIndepSet n S) : S.card ≤ maxIndepSet n := by
  refine le_csSup ⟨11 ^ n, ?_⟩ ⟨S, hS, rfl⟩
  rintro k ⟨T, _, rfl⟩
  exact card_le_pow T

theorem capacity_bddAbove : BddAbove (Set.range fun n : ℕ+ => (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)) := by
  refine ⟨11, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹) ≤ ((11 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast maxIndepSet_le_pow n.val) (inv_nonneg.mpr hn.le)
  have h2 : ((11 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) = 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn.ne', Real.rpow_one]
  exact h1.trans h2.le

/-! ### Pool words of every length -/

/-- A pool block. -/
abbrev Ltr := {x : ℕ // x ∈ POOL}

def Far {k : ℕ} (u v : Fin k → ℕ) : Prop := ∃ i, clash (u i) (v i) = false

theorem Apart.far : ∀ {u v : List ℕ}, Apart u v → ∃ i, ∃ h : i < u.length, ∃ h' : i < v.length, clash u[i] v[i] = false
  | x :: u, y :: v, h => by
    rcases h with h | h
    · exact ⟨0, by simp, by simp, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := Apart.far h
      exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | [], _, h => by simp [Apart] at h
  | _ :: _, [], h => by simp [Apart] at h

theorem clash_refl (x : ℕ) : clash x x = true := by simp [clash, near]

/-- Every pair of different words is apart. -/
def LIndep (k : ℕ) (S : Finset (Fin k → Ltr)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Far (fun i => (u i).1) fun i => (v i).1

/-- Lists of pool words of one length, pairwise apart. -/
def LL (k m : ℕ) : Prop := ∃ S : List (List ℕ), S.length = m ∧ (∀ u ∈ S, u.length = k ∧ ∀ x ∈ u, x ∈ POOL) ∧ S.Pairwise Apart

theorem LL.mul {k m k' m' : ℕ} (h : LL k m) (h' : LL k' m') : LL (k + k') (m * m') := by
  obtain ⟨S, h1, h2, h3⟩ := h
  obtain ⟨S', h1', h2', h3'⟩ := h'
  refine ⟨S.flatMap fun x => S'.map (x ++ ·), ?_, ?_, ?_⟩
  · simp [List.length_flatMap, h1, h1']
  · intro u hu
    obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    refine ⟨by simp [(h2 a ha).1, (h2' b hb).1], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact (h2 a ha).2 x hx
    · exact (h2' b hb).2 x hx
  · rw [List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact h3'.imp fun hab => Apart.right rfl hab
    · refine h3.imp fun hab u hu v hv => ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hv
      exact hab.left _ _

theorem LL.pow {k m : ℕ} (h : LL k m) : ∀ q, LL (q * k) (m ^ q)
  | 0 => ⟨[[]], by simp, by simp, by simp⟩
  | q + 1 => by
    have := (LL.pow h q).mul h
    rwa [← Nat.succ_mul, ← pow_succ] at this

theorem LL.pad (r : ℕ) : LL r 1 :=
  ⟨[List.replicate r 7], rfl, fun u hu => by
    rw [List.mem_singleton] at hu
    subst hu
    exact ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide +kernel⟩, by simp⟩

/-- Lists of words as a finite set of functions. -/
theorem LL.finset {k m : ℕ} (h : LL k m) : ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ S.card = m := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := h
  let g : {u // u ∈ S} → Fin k → Ltr := fun u i =>
    ⟨u.1[i.1]'(by rw [(h2 u.1 u.2).1]; exact i.2), (h2 u.1 u.2).2 _ (List.getElem_mem _)⟩
  have hfar : ∀ u v : {u // u ∈ S}, Apart u.1 v.1 → Far (fun i => (g u i).1) fun i => (g v i).1 := by
    intro u v huv
    obtain ⟨i, h, h', hi⟩ := huv.far
    exact ⟨⟨i, by rw [← (h2 u.1 u.2).1]; exact h⟩, hi⟩
  have hp : (S.attach.map g).Pairwise fun u v => Far (fun i => (u i).1) fun i => (v i).1 := by
    rw [List.pairwise_map]
    have : S.attach.Pairwise fun u v => Apart u.1 v.1 := by
      rw [← List.pairwise_map (f := Subtype.val) (R := Apart), List.attach_map_subtype_val]
      exact h3
    exact this.imp fun h => hfar _ _ h
  have hirr : ∀ u : Fin k → Ltr, ¬ Far (fun i => (u i).1) fun i => (u i).1 := by
    rintro u ⟨i, hi⟩
    rw [clash_refl] at hi
    exact absurd hi (by simp)
  have hnd : (S.attach.map g).Nodup := hp.imp fun {u v} h e => by subst e; exact hirr _ h
  refine ⟨(S.attach.map g).toFinset, ?_, ?_⟩
  · intro u hu v hv hne
    have : Std.Symm fun u v : Fin k → Ltr => Far (fun i => (u i).1) fun i => (v i).1 :=
      ⟨fun _ _ ⟨i, hi⟩ => ⟨i, by rw [clash_symm]; exact hi⟩⟩
    exact hp.forall (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hne
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_attach, h1]

/-- Pool words of every length `k`, at least `T^k / T^71` of them. -/
theorem seq {T : ℝ} (hT : 1 ≤ T) (hM : T ^ 71 ≤ (M : ℝ)) (k : ℕ) :
    ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ T ^ k ≤ T ^ 71 * (S.card : ℝ) := by
  have h0 : LL 71 M := final
  have h : LL (k / 71 * 71 + k % 71) (M ^ (k / 71) * 1) := (h0.pow _).mul (LL.pad _)
  rw [Nat.div_add_mod', mul_one] at h
  obtain ⟨S, hS, hc⟩ := h.finset
  refine ⟨S, hS, ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have e : T ^ k = T ^ (k % 71) * (T ^ 71) ^ (k / 71) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hc, e, Nat.cast_pow]
  exact mul_le_mul (pow_le_pow_right₀ hT (Nat.mod_lt _ (by norm_num)).le) (pow_le_pow_left₀ (pow_nonneg hT0 _) hM _)
    (by positivity) (by positivity)

/-! ### The 12 outside blocks -/

/-- One of the 12 blocks. -/
def outVal (b : Fin 12) : ℕ := OUT.getD b.val 0

theorem out_facts : (∀ b : Fin 12, outVal b ∉ POOL ∧ ∀ x ∈ POOL, clash (outVal b) x = false) ∧
    ∀ b b' : Fin 12, b ≠ b' → clash (outVal b) (outVal b') = false := by
  decide +kernel

theorem outVal_inj {b b' : Fin 12} (h : outVal b = outVal b') : b = b' := by
  by_contra hne
  have := out_facts.2 b b' hne
  rw [h, clash_refl] at this
  exact absurd this (by simp)

section mix
variable {N : ℕ}

/-- A pool word on the places of `K`, an outside block on every other place. -/
noncomputable def mixMk (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 12) : Fin N → ℕ :=
  fun i => if h : i ∈ K then (s (K.equivFin ⟨i, h⟩)).1 else outVal (c ⟨i, h⟩)

theorem mixMk_mem_pool (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 12) (i : Fin N) :
    mixMk K s c i ∈ POOL ↔ i ∈ K := by
  unfold mixMk
  by_cases h : i ∈ K
  · simp only [h, dite_true, iff_true]; exact (s _).2
  · simp only [h, dite_false, iff_false]; exact (out_facts.1 _).1

theorem mixMk_at (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 12) (r : Fin K.card) :
    mixMk K s c (K.equivFin.symm r).1 = (s r).1 := by
  unfold mixMk
  have h : (K.equivFin.symm r).1 ∈ K := (K.equivFin.symm r).2
  simp only [h, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem mixMk_off (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 12) (j : {i // i ∉ K}) :
    mixMk K s c j.1 = outVal (c j) := by
  unfold mixMk
  simp only [j.2, dite_false, Subtype.coe_eta]

theorem mixMk_sep_same {K : Finset (Fin N)} {s₁ s₂ : Fin K.card → Ltr} {c₁ c₂ : {i // i ∉ K} → Fin 12}
    (hind : s₁ ≠ s₂ → Far (fun r => (s₁ r).1) fun r => (s₂ r).1) (hne : mixMk K s₁ c₁ ≠ mixMk K s₂ c₂) :
    Far (mixMk K s₁ c₁) (mixMk K s₂ c₂) := by
  by_cases hss : s₁ = s₂
  · subst hss
    by_cases hcc : c₁ = c₂
    · exact absurd (by rw [hcc]) hne
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hcc
      refine ⟨j.1, ?_⟩
      rw [mixMk_off, mixMk_off]
      exact out_facts.2 _ _ hj
  · obtain ⟨r, hr⟩ := hind hss
    refine ⟨(K.equivFin.symm r).1, ?_⟩
    rw [mixMk_at, mixMk_at]
    exact hr

theorem mixMk_sep_diff {K₁ K₂ : Finset (Fin N)} (s₁ : Fin K₁.card → Ltr) (s₂ : Fin K₂.card → Ltr)
    (c₁ : {i // i ∉ K₁} → Fin 12) (c₂ : {i // i ∉ K₂} → Fin 12) (hK : K₁ ≠ K₂) :
    Far (mixMk K₁ s₁ c₁) (mixMk K₂ s₂ c₂) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ K₁ ↔ i ∈ K₂) := by
    by_contra h
    push Not at h
    exact hK (Finset.ext h)
  refine ⟨i, ?_⟩
  by_cases h1 : i ∈ K₁
  · have h2 : i ∉ K₂ := fun h2 => hi ⟨fun _ => h2, fun _ => h1⟩
    have hv : mixMk K₂ s₂ c₂ i = outVal (c₂ ⟨i, h2⟩) := mixMk_off K₂ s₂ c₂ ⟨i, h2⟩
    rw [hv, clash_symm]
    exact (out_facts.1 _).2 _ ((mixMk_mem_pool K₁ s₁ c₁ i).mpr h1)
  · have h2 : i ∈ K₂ := by
      by_contra h2
      exact hi ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hv : mixMk K₁ s₁ c₁ i = outVal (c₁ ⟨i, h1⟩) := mixMk_off K₁ s₁ c₁ ⟨i, h1⟩
    rw [hv]
    exact (out_facts.1 _).2 _ ((mixMk_mem_pool K₂ s₂ c₂ i).mpr h2)

theorem mixMk_inj (K : Finset (Fin N)) :
    Function.Injective fun p : (Fin K.card → Ltr) × ({i // i ∉ K} → Fin 12) => mixMk K p.1 p.2 := by
  rintro ⟨s, c⟩ ⟨s', c'⟩ h
  simp only at h
  have hs : s = s' := by
    funext r
    have := congrFun h (K.equivFin.symm r).1
    rw [mixMk_at, mixMk_at] at this
    exact Subtype.ext this
  have hc : c = c' := by
    funext j
    have := congrFun h j.1
    rw [mixMk_off, mixMk_off] at this
    exact outVal_inj this
  rw [hs, hc]

/-- All mixed words with pool part on `K`, the pool words of length `k` taken from `SS k`. -/
noncomputable def mixPiece (SS : (k : ℕ) → Finset (Fin k → Ltr)) (K : Finset (Fin N)) : Finset (Fin N → ℕ) :=
  (SS K.card ×ˢ (Finset.univ : Finset ({i // i ∉ K} → Fin 12))).image fun p => mixMk K p.1 p.2

noncomputable def mixBig (SS : (k : ℕ) → Finset (Fin k → Ltr)) : Finset (Fin N → ℕ) :=
  (Finset.univ : Finset (Finset (Fin N))).biUnion (mixPiece SS)

theorem mixBig_sep (SS : (k : ℕ) → Finset (Fin k → Ltr)) (hSS : ∀ k, LIndep k (SS k)) :
    ∀ u ∈ mixBig (N := N) SS, ∀ v ∈ mixBig SS, u ≠ v → Far u v := by
  intro u hu v hv hne
  obtain ⟨K₁, _, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨K₂, _, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨⟨s₁, c₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨s₂, c₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hv
  by_cases hK : K₁ = K₂
  · subst hK
    exact mixMk_sep_same (hSS _ s₁ (Finset.mem_product.mp hp₁).1 s₂ (Finset.mem_product.mp hp₂).1) hne
  · exact mixMk_sep_diff s₁ s₂ c₁ c₂ hK

theorem card_compl_sub (K : Finset (Fin N)) : Fintype.card {i // i ∉ K} = N - K.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

theorem mixBig_card (SS : (k : ℕ) → Finset (Fin k → Ltr)) :
    (mixBig (N := N) SS).card = ∑ K : Finset (Fin N), (SS K.card).card * 12 ^ (N - K.card) := by
  unfold mixBig
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun K _ => ?_
    unfold mixPiece
    rw [Finset.card_image_of_injective _ (mixMk_inj K), Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_compl_sub]
  · intro K₁ _ K₂ _ hK
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨⟨s₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨⟨s₂, c₂⟩, _, he⟩ := Finset.mem_image.mp hw₂
    apply hK
    ext i
    rw [← mixMk_mem_pool K₁ s₁ c₁ i, ← mixMk_mem_pool K₂ s₂ c₂ i, he]

/-! ### Blocks as letters -/

/-- Letter `i` of a block. -/
def dig (x : ℕ) (i : Fin 3) : Fin 11 := ⟨x / 11 ^ i.val % 11, Nat.mod_lt _ (by norm_num)⟩

theorem near_iff (x y : ℕ) : near x y = true ↔
    adjC11 ⟨x % 11, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 11, Nat.mod_lt _ (by norm_num)⟩ := by
  simp only [near, adjC11, Bool.or_eq_true, beq_iff_eq, Fin.mk.injEq]
  omega

theorem clash_of_dig {x y : ℕ} (h : ∀ i, adjC11 (dig x i) (dig y i)) : clash x y = true := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [dig, Fin.val_zero, pow_zero, Nat.div_one] at h0
  simp only [dig, Fin.val_one, pow_one] at h1
  simp only [dig, Fin.val_two] at h2
  norm_num at h2
  unfold clash
  rw [(near_iff _ _).mpr h0, (near_iff _ _).mpr h1, (near_iff _ _).mpr h2]
  rfl

/-- Spell each block out as its three letters. -/
def mixEnc (w : Fin N → ℕ) : Fin (N * 3) → Fin 11 := fun k => dig (w (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem enc_far {u v : Fin N → ℕ} (h : Far u v) : ∃ k, ¬ adjC11 (mixEnc u k) (mixEnc v k) := by
  obtain ⟨g, hg⟩ := h
  have : ∃ i : Fin 3, ¬ adjC11 (dig (u g) i) (dig (v g) i) := by
    by_contra hall
    push Not at hall
    rw [clash_of_dig hall] at hg
    exact absurd hg (by simp)
  obtain ⟨i, hi⟩ := this
  refine ⟨finProdFinEquiv (g, i), ?_⟩
  simpa [mixEnc] using hi

theorem mixBig_letters (SS : (k : ℕ) → Finset (Fin k → Ltr)) (hSS : ∀ k, LIndep k (SS k)) :
    IsIndepSet (N * 3) ((mixBig (N := N) SS).image mixEnc) ∧
      ((mixBig (N := N) SS).image mixEnc).card = (mixBig (N := N) SS).card := by
  have hsep := mixBig_sep (N := N) SS hSS
  constructor
  · intro x hx y hy hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk⟩ := enc_far (hsep u hu v hv fun e => hadj.1 (by rw [e]))
    exact hk (hadj.2 k)
  · refine Finset.card_image_of_injOn fun u hu v hv he => ?_
    by_contra huv
    obtain ⟨k, hk⟩ := enc_far (hsep u hu v hv huv)
    exact hk (by rw [show mixEnc u = mixEnc v from he]; exact adjC11_refl _)

end mix

/-! ### The bound -/

theorem capacity_gt {T : ℝ} (hT : 1 ≤ T) (hM : T ^ 71 ≤ (M : ℝ)) {R : ℝ} (hR : 0 < R) (hR3 : R ^ 3 < T + 12) :
    R < shannonCapacityC11 := by
  choose SS hSS hb using seq hT hM
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hTn : 0 < T ^ 71 := pow_pos hT0 _
  have hR30 : 0 < R ^ 3 := pow_pos hR 3
  set a : ℝ := (T + 12) / R ^ 3
  have ha : 1 < a := (one_lt_div hR30).mpr hR3
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T ^ 71) ha
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      exact absurd hN (not_lt.mpr (one_le_pow₀ hT))
    · exact h
  obtain ⟨hind, hcard⟩ := mixBig_letters (N := N) SS hSS
  have hsum : (T + 12) ^ N ≤ T ^ 71 * ((mixBig (N := N) SS).card : ℝ) := by
    rw [mixBig_card, Nat.cast_sum, Finset.mul_sum]
    have key := Finset.sum_pow_mul_eq_add_pow T 12 (Finset.univ : Finset (Fin N))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at key
    rw [← key]
    refine Finset.sum_le_sum fun K _ => ?_
    push_cast
    have h2 : (0 : ℝ) ≤ 12 ^ (N - K.card) := by positivity
    calc T ^ K.card * 12 ^ (N - K.card) ≤ (T ^ 71 * ((SS K.card).card : ℝ)) * 12 ^ (N - K.card) :=
          mul_le_mul_of_nonneg_right (hb K.card) h2
      _ = T ^ 71 * (((SS K.card).card : ℝ) * 12 ^ (N - K.card)) := by ring
  have hlt : R ^ (N * 3) < (((mixBig (N := N) SS).image mixEnc).card : ℝ) := by
    rw [hcard]
    have e1 : (T + 12) ^ N = a ^ N * (R ^ 3) ^ N := by
      rw [← mul_pow, show a * R ^ 3 = T + 12 from div_mul_cancel₀ _ hR30.ne']
    have h3 : T ^ 71 * (R ^ 3) ^ N < a ^ N * (R ^ 3) ^ N := mul_lt_mul_of_pos_right hN (pow_pos hR30 N)
    rw [← e1] at h3
    have h5 := lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hsum) hTn.le
    rwa [← pow_mul, mul_comm 3 N] at h5
  have hmax : R ^ (N * 3) < (maxIndepSet (N * 3) : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast card_le_maxIndepSet hind)
  have hd : 0 < N * 3 := Nat.mul_pos hNpos (by norm_num)
  have hd' : (0 : ℝ) < ((N * 3 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hroot := Real.rpow_lt_rpow (pow_nonneg hR.le (N * 3)) hmax (inv_pos.mpr hd')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_inv_cancel₀ hd'.ne', Real.rpow_one] at hroot
  exact lt_of_lt_of_le hroot (le_ciSup capacity_bddAbove ⟨N * 3, hd⟩)

/-- **The Shannon capacity of the 11-cycle is above 5.29557437569380739731.** -/
theorem c11_bound : (529557437569380739731 / 10 ^ 20 : ℝ) < shannonCapacityC11 := by
  have hD : (0 : ℝ) < tDen := by norm_num [tDen]
  have hT : (1 : ℝ) ≤ (tNum : ℝ) / tDen := (one_le_div hD).mpr (by exact_mod_cast t_ge)
  have hM : ((tNum : ℝ) / tDen) ^ 71 ≤ (M : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hD _)]
    exact_mod_cast t_pow
  refine capacity_gt hT hM (by norm_num) ?_
  have h : (rNum : ℝ) ^ 3 * tDen < (tNum + 12 * tDen) * (rDen : ℝ) ^ 3 := by exact_mod_cast r_lt
  have hr : (529557437569380739731 / 10 ^ 20 : ℝ) = (rNum : ℝ) / rDen := by norm_num [rNum, rDen]
  have hrD : (0 : ℝ) < (rDen : ℝ) ^ 3 := by norm_num [rDen]
  rw [hr, div_pow, div_lt_iff₀ hrD]
  have e : ((tNum : ℝ) / tDen + 12) * (rDen : ℝ) ^ 3 = (tNum + 12 * tDen) * (rDen : ℝ) ^ 3 / tDen := by
    field_simp
  rw [e, lt_div_iff₀ hD]
  exact h

end C11

#print axioms C11.c11_bound
