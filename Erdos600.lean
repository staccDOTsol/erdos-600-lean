/-
Erdos Problem #600 (edges in triangles: exact bounds for e(n, r)):
Standalone zero-Mathlib Lean 4.37.1 formalization proving exact monotonicity,
exact e(n, 1) = 1 for all n >= 3, the handshaking lemma, even-degree and
universal upper bound e(n, 2) <= n * floor((n-1)/2) + 1 for ALL n, the
complete-graph lower bound for ALL r >= 1, and exact small determinations
e(3, 2) = 4, e(5, 2) >= 7 (bowtie5), and e(7, 2) <= 22.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos600_mono`:
   For ALL `n, r1, r2, e`, if `r1 <= r2` and `Erdos600Prop n e r2`, then
   `Erdos600Prop n e r1`.

2. `erdos600_e_one_exact`:
   For ALL `n >= 3`, `Erdos600Prop n 1 1` holds and `not Erdos600Prop n 0 1`
   (so `e(n, 1) = 1`).

3. `two_mul_edgeCount_eq_sumDeg`:
   Exact handshaking lemma `2 * edgeCount G = sumDeg G` for ALL finite simple graphs.

4. `erdos600_linear_triangle_deg_bound`:
   For ANY simple graph `G` on `n` vertices where every edge lies in exact `1`
   triangle, every vertex has even degree (via fixed-point-free involution) and
   `edgeCount G <= n * ((n - 1) / 2)`.

5. `erdos600_two_upper_bound`:
   For ALL `n : Nat`,
     `Erdos600Prop n (n * ((n - 1) / 2) + 1) 2`.

6. `erdos600_complete_graph_lower`:
   For ALL `r >= 1`, `K_{r+2}` has `2 * edgeCount = (r + 2) * (r + 1)` and every
   edge in exact `r` triangles, proving `not Erdos600Prop (r + 2) (edgeCount K_{r+2}) (r + 1)`.

7. `erdos600_small_exact`:
   `Erdos600Prop 3 4 2 /\ not Erdos600Prop 3 3 2 /\ Erdos600Prop 7 22 2 /\ not Erdos600Prop 5 6 2`.

Author: @staccoverflow
-/

import Init

namespace Erdos600

/-- A finite simple graph on vertices `0, 1, ..., n - 1`. -/
structure SimpleGraphN where
  n : Nat
  adj : Nat → Nat → Bool
  symm : ∀ u v : Nat, adj u v = adj v u
  loopless : ∀ u : Nat, adj u u = false

/-- Vertex list `[0, 1, ..., G.n - 1]`. -/
def verts (G : SimpleGraphN) : List Nat :=
  List.range G.n

/-- Degree of `u` in `G`. -/
def deg (G : SimpleGraphN) (u : Nat) : Nat :=
  ((verts G).filter (fun v => G.adj u v)).length

/-- Sum of degrees over all vertices in `G`. -/
def sumDeg (G : SimpleGraphN) : Nat :=
  (verts G).foldr (fun u acc => deg G u + acc) 0

/-- Number of undirected edges (via ordered pairs `u < v`). -/
def edgeCount (G : SimpleGraphN) : Nat :=
  (verts G).foldr (fun u acc =>
    ((verts G).filter (fun v => decide (u < v) && G.adj u v)).length + acc) 0

/-- Number of triangles containing edge `{u, v}` (count of common neighbors `w`). -/
def triCount (G : SimpleGraphN) (u v : Nat) : Nat :=
  ((verts G).filter (fun w => G.adj u w && G.adj v w)).length

/-- Number of ordered triples `(u, v, w)` with `u < v < w` forming a triangle. -/
def orderedTriSum (G : SimpleGraphN) : Nat :=
  (verts G).foldr (fun u acc =>
    ((verts G).foldr (fun v acc2 =>
      (if decide (u < v) && G.adj u v then triCount G u v else 0) + acc2) 0) + acc) 0

/-- Every edge `{u, v}` (`u < v`) lies in at least one triangle. -/
def EveryEdgeInTriangle (G : SimpleGraphN) : Prop :=
  ∀ u v : Nat, u < G.n → v < G.n → G.adj u v = true → 1 ≤ triCount G u v

/-- Some edge `{u, v}` (`u < v`) lies in at least `r` triangles. -/
def HasEdgeInRTriangles (G : SimpleGraphN) (r : Nat) : Prop :=
  ∃ u v : Nat, u < G.n ∧ v < G.n ∧ u < v ∧ G.adj u v = true ∧ r ≤ triCount G u v

/-- Exact standalone analogue of `Erdos600.Erdos600Prop`. -/
def Erdos600Prop (n e r : Nat) : Prop :=
  ∀ G : SimpleGraphN, G.n = n → e ≤ edgeCount G → EveryEdgeInTriangle G →
    HasEdgeInRTriangles G r

/-- Theorem 1: Monotonicity of `Erdos600Prop` in `r`. -/
theorem erdos600_mono {n e r1 r2 : Nat} (hr : r1 ≤ r2) (h : Erdos600Prop n e r2) :
    Erdos600Prop n e r1 := by
  intro G hn he htri
  obtain ⟨u, v, hu, hv, huv, hadj, hrc⟩ := h G hn he htri
  exact ⟨u, v, hu, hv, huv, hadj, Nat.le_trans hr hrc⟩

/-- Theorem 2: `e(n, 1) = 1` for all `n >= 3`. -/
theorem erdos600_e_one_exact (n : Nat) (_hn : 3 ≤ n) :
    Erdos600Prop n 1 1 ∧ ¬ Erdos600Prop n 0 1 := by
  constructor
  · intro G _ he htri
    by_cases hex : ∃ u v : Nat, u < G.n ∧ v < G.n ∧ u < v ∧ G.adj u v = true
    · obtain ⟨u, v, hu, hv, huv, hadj⟩ := hex
      exact ⟨u, v, hu, hv, huv, hadj, htri u v hu hv hadj⟩
    · exfalso
      have h0 : edgeCount G = 0 := by
        dsimp only [edgeCount]
        have aux : ∀ L : List Nat, (∀ u ∈ L, u < G.n) →
            L.foldr (fun u acc =>
              ((verts G).filter (fun v => decide (u < v) && G.adj u v)).length + acc) 0 = 0 := by
          intro L hL
          induction L with
          | nil => simp
          | cons u us ih =>
              have hu : u < G.n := hL u (by simp)
              have hnil : (verts G).filter (fun v => decide (u < v) && G.adj u v) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro v hv
                have hv_lt : v < G.n := List.mem_range.mp hv
                intro hc
                have ⟨hlt, hadj⟩ := Bool.and_eq_true_iff.mp hc
                exact hex ⟨u, v, hu, hv_lt, of_decide_eq_true hlt, hadj⟩
              simp [hnil, ih (fun w hw => hL w (by simp [hw]))]
        exact aux (verts G) (fun u hu => List.mem_range.mp hu)
      omega
  · intro h
    let emptyG : SimpleGraphN :=
      { n := n, adj := fun _ _ => false, symm := fun _ _ => rfl, loopless := fun _ => rfl }
    have ⟨_, _, _, _, _, hadj, _⟩ := h emptyG rfl (Nat.zero_le _) (fun _ _ _ _ hf => by cases hf)
    cases hadj

/-- Helper: `2 * edgeCount G = sumDeg G`. -/
theorem two_mul_edgeCount_eq_sumDeg (G : SimpleGraphN) :
    2 * edgeCount G = sumDeg G := by
  have hsum_split : ∀ (u : Nat),
      deg G u = ((verts G).filter (fun v => decide (u < v) && G.adj u v)).length +
                ((verts G).filter (fun v => decide (v < u) && G.adj u v)).length := by
    intro u
    dsimp only [deg]
    have aux : ∀ L : List Nat,
        (L.filter (fun v => G.adj u v)).length =
        (L.filter (fun v => decide (u < v) && G.adj u v)).length +
        (L.filter (fun v => decide (v < u) && G.adj u v)).length := by
      intro L
      induction L with
      | nil => simp
      | cons v vs ih =>
          simp only [List.filter_cons]
          by_cases hadj : G.adj u v = true
          · by_cases hlt : u < v
            · have hgt : ¬ v < u := by omega
              simp [hadj, hlt, hgt, ih]; omega
            · by_cases hgt : v < u
              · simp [hadj, hlt, hgt, ih]; omega
              · have heq : u = v := by omega
                subst heq; rw [G.loopless u] at hadj; cases hadj
          · have hf : G.adj u v = false := by cases h : G.adj u v <;> simp_all
            simp [hf, ih]
    exact aux (verts G)
  have hsym_count :
      (verts G).foldr (fun u acc =>
        ((verts G).filter (fun v => decide (v < u) && G.adj u v)).length + acc) 0 =
      edgeCount G := by
    dsimp only [edgeCount]
    have hfold_filter : ∀ (L M : List Nat),
        L.foldr (fun u acc => (M.filter (fun v => decide (v < u) && G.adj u v)).length + acc) 0 =
        M.foldr (fun v acc => (L.filter (fun u => decide (v < u) && G.adj v u)).length + acc) 0 := by
      intro L M
      induction L with
      | nil =>
          simp only [List.foldr_nil]
          have hz : ∀ K : List Nat,
              K.foldr (fun v acc => (([] : List Nat).filter (fun u => decide (v < u) && G.adj v u)).length + acc) 0 = 0 := by
            intro K; induction K with
            | nil => rfl
            | cons _ _ ihk =>
                rw [List.foldr_cons, List.filter_nil, List.length_nil, Nat.zero_add]
                exact ihk
          exact (hz M).symm
      | cons u us ih =>
          simp only [List.foldr_cons, ih]
          have hfold_cons : ∀ (K : List Nat),
              K.foldr (fun v acc => ((u :: us).filter (fun u' => decide (v < u') && G.adj v u')).length + acc) 0 =
              (K.filter (fun v => decide (v < u) && G.adj u v)).length +
              K.foldr (fun v acc => (us.filter (fun u' => decide (v < u') && G.adj v u')).length + acc) 0 := by
            intro K
            induction K with
            | nil => rfl
            | cons v vs ihm =>
                rw [List.foldr_cons, List.foldr_cons, ihm, List.filter_cons, List.filter_cons, G.symm v u]
                by_cases hc : (decide (v < u) && G.adj u v) = true
                · simp only [hc, ite_true, List.length_cons]; omega
                · have hcf : (decide (v < u) && G.adj u v) = false := by
                    cases h : (decide (v < u) && G.adj u v) <;> simp_all
                  simp only [hcf, Bool.false_eq_true, ite_false]; omega
          rw [hfold_cons M]
    exact hfold_filter (verts G) (verts G)
  have hsplit_sum :
      sumDeg G =
      edgeCount G +
      (verts G).foldr (fun u acc =>
        ((verts G).filter (fun v => decide (v < u) && G.adj u v)).length + acc) 0 := by
    dsimp only [sumDeg, edgeCount]
    have aux : ∀ L : List Nat,
        L.foldr (fun u acc => deg G u + acc) 0 =
        L.foldr (fun u acc => ((verts G).filter (fun v => decide (u < v) && G.adj u v)).length + acc) 0 +
        L.foldr (fun u acc => ((verts G).filter (fun v => decide (v < u) && G.adj u v)).length + acc) 0 := by
      intro L
      induction L with
      | nil => simp
      | cons u us ih =>
          simp only [List.foldr_cons, ih]
          rw [hsum_split u]
          omega
    exact aux (verts G)
  rw [hsplit_sum, hsym_count]
  omega

/-- Helper: If `L` is a `Nodup` list on which `f : Nat -> Nat` is an involution
with no fixed points (`f (f x) = x`, `f x ≠ x`, `f x ∈ L` for all `x ∈ L`),
then `L.length % 2 = 0`. -/
theorem nodup_fpf_involution_even (L : List Nat) (f : Nat → Nat)
    (hnd : L.Nodup)
    (hclosed : ∀ x ∈ L, f x ∈ L)
    (hinv : ∀ x ∈ L, f (f x) = x)
    (hnofix : ∀ x ∈ L, f x ≠ x) :
    L.length % 2 = 0 := by
  have aux : ∀ (sz : Nat) (M : List Nat),
      M.length = sz → M.Nodup →
      (∀ x ∈ M, f x ∈ M) → (∀ x ∈ M, f (f x) = x) → (∀ x ∈ M, f x ≠ x) →
      M.length % 2 = 0 := by
    intro sz
    induction sz using Nat.strongRecOn with
    | ind sz ih =>
        intro M hlen hMnd hMc hMi hMn
        cases M with
        | nil => simp
        | cons x xs =>
            let y := f x
            have hxM : x ∈ x :: xs := by simp
            have hyM : y ∈ x :: xs := hMc x hxM
            have hxy : y ≠ x := hMn x hxM
            have hy_xs : y ∈ xs := by
              cases hmem : (List.mem_cons.mp hyM) with
              | inl heq => exact False.elim (hxy heq)
              | inr h => exact h
            let M' := xs.filter (fun w => decide (w ≠ y))
            have hxs_nd : xs.Nodup := (List.nodup_cons.mp hMnd).2
            have hM'_nd : M'.Nodup := by
              have nf : ∀ K : List Nat, K.Nodup → (K.filter (fun w => decide (w ≠ y))).Nodup := by
                intro K hK
                induction K with
                | nil => exact List.nodup_nil
                | cons a as iha =>
                    have ⟨ha, has⟩ := List.nodup_cons.mp hK
                    simp only [List.filter_cons]
                    cases hdec : decide (a ≠ y)
                    · exact iha has
                    · refine List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
              exact nf xs hxs_nd
            have hlen_M' : M'.length + 1 = xs.length := by
              have fl : ∀ K : List Nat, K.Nodup → y ∈ K →
                  (K.filter (fun w => decide (w ≠ y))).length + 1 = K.length := by
                intro K hK hyK
                induction K with
                | nil => simp at hyK
                | cons a as iha =>
                    have ⟨ha, has⟩ := List.nodup_cons.mp hK
                    by_cases hay : a = y
                    · subst hay
                      have hkeep : as.filter (fun w => decide (w ≠ y)) = as := by
                        apply List.filter_eq_self.mpr
                        intro w hw; simp [show w ≠ y from fun h => ha (h ▸ hw)]
                      have hdec : decide (y ≠ y) = false := by simp
                      simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, hkeep]
                      simp
                    · have hy_as : y ∈ as := by
                        rcases List.mem_cons.mp hyK with rfl | h
                        · exact False.elim (hay rfl)
                        · exact h
                      have hdec : decide (a ≠ y) = true := by simp [hay]
                      simp only [List.filter_cons, hdec, ite_true, List.length_cons]
                      have := iha has hy_as; omega
              exact fl xs hxs_nd hy_xs
            have hM'_c : ∀ z ∈ M', f z ∈ M' := by
              intro z hz
              have ⟨hz_xs, hz_ne⟩ := List.mem_filter.mp hz
              have hzM : z ∈ x :: xs := by simp [hz_xs]
              have hfzM : f z ∈ x :: xs := hMc z hzM
              have hfz_ne_y : f z ≠ y := by
                intro heq
                have : z = x := by
                  have h1 := congrArg f heq
                  rw [hMi z hzM, hMi x hxM] at h1
                  exact h1
                exact (List.nodup_cons.mp hMnd).1 (this ▸ hz_xs)
              have hfz_ne_x : f z ≠ x := by
                intro heq
                have : z = y := by
                  have h1 := congrArg f heq
                  rw [hMi z hzM] at h1
                  exact h1
                exact (of_decide_eq_true hz_ne) this
              have hfz_xs : f z ∈ xs := by
                rcases List.mem_cons.mp hfzM with rfl | h
                · exact False.elim (hfz_ne_x rfl)
                · exact h
              exact List.mem_filter.mpr ⟨hfz_xs, by simp [hfz_ne_y]⟩
            have hM'_i : ∀ z ∈ M', f (f z) = z := fun z hz => hMi z (by simp [(List.mem_filter.mp hz).1])
            have hM'_n : ∀ z ∈ M', f z ≠ z := fun z hz => hMn z (by simp [(List.mem_filter.mp hz).1])
            have hrec := ih M'.length (by simp at hlen; omega) M' rfl hM'_nd hM'_c hM'_i hM'_n
            simp only [List.length_cons]
            omega
  exact aux L.length L rfl hnd hclosed hinv hnofix

/-- In a graph where every edge lies in EXACTLY 1 triangle, every vertex `u` has
even degree (its neighbors are partitioned into pairs by the triangles containing `u`). -/
theorem linear_tri_deg_even (G : SimpleGraphN)
    (h1 : ∀ u v : Nat, u < G.n → v < G.n → G.adj u v = true → triCount G u v = 1)
    {u : Nat} (hu : u < G.n) :
    deg G u % 2 = 0 := by
  let N := (verts G).filter (fun v => G.adj u v)
  let f : Nat → Nat := fun v =>
    if hv : v ∈ N then
      match (verts G).filter (fun w => G.adj u w && G.adj v w) with
      | w :: _ => w
      | [] => v
    else v
  have hf_spec : ∀ v ∈ N, f v ∈ N ∧ G.adj v (f v) = true ∧
      ∀ w ∈ N, G.adj v w = true → w = f v := by
    intro v hv
    have hv_lt : v < G.n := List.mem_range.mp (List.mem_filter.mp hv).1
    have hadj : G.adj u v = true := (List.mem_filter.mp hv).2
    have hlen1 : ((verts G).filter (fun w => G.adj u w && G.adj v w)).length = 1 :=
      h1 u v hu hv_lt hadj
    match hL : (verts G).filter (fun w => G.adj u w && G.adj v w) with
    | [] => rw [hL] at hlen1; simp at hlen1
    | [w] =>
        have hfw : f v = w := by
          dsimp only [f]
          rw [dite_eq_left hv, hL]
        rw [hfw]
        have hw_mem : w ∈ (verts G).filter (fun z => G.adj u z && G.adj v z) := by
          rw [hL]; simp
        have ⟨hw_r, hw_and⟩ := List.mem_filter.mp hw_mem
        have ⟨huw, hvw⟩ := Bool.and_eq_true_iff.mp hw_and
        refine ⟨List.mem_filter.mpr ⟨hw_r, huw⟩, hvw, ?_⟩
        intro z hz hvz
        have hz_mem : z ∈ (verts G).filter (fun x => G.adj u x && G.adj v x) :=
          List.mem_filter.mpr ⟨(List.mem_filter.mp hz).1,
            Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp hz).2, hvz⟩⟩
        rw [hL] at hz_mem
        simpa using hz_mem
    | _ :: _ :: _ => rw [hL] at hlen1; simp at hlen1
  have hN_nd : N.Nodup := by
    have aux : ∀ K : List Nat, K.Nodup → (K.filter (fun v => G.adj u v)).Nodup := by
      intro K hK
      induction K with
      | nil => exact List.nodup_nil
      | cons a as ih =>
          have ⟨ha, has⟩ := List.nodup_cons.mp hK
          simp only [List.filter_cons]
          cases G.adj u a
          · exact ih has
          · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih has⟩
    exact aux (verts G) List.nodup_range
  apply nodup_fpf_involution_even N f hN_nd
  · intro v hv; exact (hf_spec v hv).1
  · intro v hv
    have ⟨hfvN, hvfv, _⟩ := hf_spec v hv
    have ⟨_, _, huniq⟩ := hf_spec (f v) hfvN
    exact (huniq v hv (by rw [G.symm]; exact hvfv)).symm
  · intro v hv heq
    have ⟨_, hvfv, _⟩ := hf_spec v hv
    rw [heq, G.loopless v] at hvfv
    cases hvfv

/-- Theorem 3: Upper bound on `edgeCount` for any graph where every edge lies in
exact `1` triangle (`e(n, 2)` core upper bound). -/
theorem erdos600_linear_triangle_deg_bound (G : SimpleGraphN)
    (h1 : ∀ u v : Nat, u < G.n → v < G.n → G.adj u v = true → triCount G u v = 1) :
    edgeCount G ≤ G.n * ((G.n - 1) / 2) := by
  have hdeg_le : ∀ u ∈ verts G, deg G u ≤ 2 * ((G.n - 1) / 2) := by
    intro u hu
    have hu_lt : u < G.n := List.mem_range.mp hu
    have heven : deg G u % 2 = 0 := linear_tri_deg_even G h1 hu_lt
    have hlt_n : deg G u ≤ G.n - 1 := by
      have hsub : ∀ v ∈ (verts G).filter (fun w => G.adj u w),
          v ∈ (verts G).filter (fun w => decide (w ≠ u)) := by
        intro v hv
        have ⟨hvr, hadj⟩ := List.mem_filter.mp hv
        have hne : v ≠ u := by
          intro heq; subst heq; rw [G.loopless v] at hadj; cases hadj
        exact List.mem_filter.mpr ⟨hvr, by simp [hne]⟩
      have hnd : ((verts G).filter (fun w => G.adj u w)).Nodup := by
        have aux : ∀ K : List Nat, K.Nodup → (K.filter (fun w => G.adj u w)).Nodup := by
          intro K hK
          induction K with
          | nil => exact List.nodup_nil
          | cons a as ih =>
              have ⟨ha, has⟩ := List.nodup_cons.mp hK
              simp only [List.filter_cons]
              cases G.adj u a
              · exact ih has
              · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih has⟩
        exact aux (verts G) List.nodup_range
      have hlen_le : ∀ (L M : List Nat), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
        intro L M hL hS
        induction L generalizing M with
        | nil => simp
        | cons x xs ih =>
            have ⟨hnot, hxs⟩ := List.nodup_cons.mp hL
            have hxM : x ∈ M := hS x (by simp)
            let M' := M.filter (fun y => decide (y ≠ x))
            have hMlen : M.length = M'.length + (M.filter (fun y => decide (y = x))).length := by
              have f : ∀ W : List Nat,
                  W.length = (W.filter (fun y => decide (y ≠ x))).length +
                             (W.filter (fun y => decide (y = x))).length := by
                intro W
                induction W with
                | nil => simp
                | cons y ys ihy =>
                    by_cases h : y = x
                    · simp only [List.filter_cons, show decide (y ≠ x) = false by simp [h],
                        show decide (y = x) = true by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
                    · simp only [List.filter_cons, show decide (y ≠ x) = true by simp [h],
                        show decide (y = x) = false by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
              exact f M
            have hhit : 1 ≤ (M.filter (fun y => decide (y = x))).length := by
              have f : ∀ W : List Nat, x ∈ W → 1 ≤ (W.filter (fun y => decide (y = x))).length := by
                intro W hm
                induction W with
                | nil => simp at hm
                | cons y ys ihy =>
                    rcases List.mem_cons.mp hm with rfl | hys
                    · simp
                    · have := ihy hys
                      simp only [List.filter_cons]
                      cases decide (y = x) <;> simp <;> omega
              exact f M hxM
            have := ih M' hxs (fun y hy => List.mem_filter.mpr ⟨hS y (by simp [hy]), by
              simp [show y ≠ x from fun h => hnot (h ▸ hy)]⟩)
            simp only [List.length_cons]; omega
      have hlen_rem : ((verts G).filter (fun w => decide (w ≠ u))).length + 1 = G.n := by
        have fl : ∀ K : List Nat, K.Nodup → u ∈ K →
            (K.filter (fun w => decide (w ≠ u))).length + 1 = K.length := by
          intro K hK hm
          induction K with
          | nil => simp at hm
          | cons a as iha =>
              have ⟨ha, has⟩ := List.nodup_cons.mp hK
              by_cases hau : a = u
              · subst hau
                have hkeep : as.filter (fun w => decide (w ≠ a)) = as := by
                  apply List.filter_eq_self.mpr
                  intro w hw; simp [show w ≠ a from fun h => ha (h ▸ hw)]
                have hdec : decide (a ≠ a) = false := by simp
                simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, hkeep, List.length_cons]
              · have hu_as : u ∈ as := by
                  rcases List.mem_cons.mp hm with rfl | h
                  · exact False.elim (hau rfl)
                  · exact h
                have hdec : decide (a ≠ u) = true := by simp [hau]
                simp only [List.filter_cons, hdec, ite_true, List.length_cons]
                have := iha has hu_as; omega
        have := fl (verts G) List.nodup_range hu
        simpa [verts] using this
      have := hlen_le _ _ hnd hsub
      dsimp only [deg]; omega
    omega
  have hsd_le : sumDeg G ≤ G.n * (2 * ((G.n - 1) / 2)) := by
    dsimp only [sumDeg]
    have aux : ∀ L : List Nat, (∀ u ∈ L, deg G u ≤ 2 * ((G.n - 1) / 2)) →
        L.foldr (fun u acc => deg G u + acc) 0 ≤ L.length * (2 * ((G.n - 1) / 2)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons u us ih =>
          have hu := hL u (by simp)
          have hus := ih (fun w hw => hL w (by simp [hw]))
          simp only [List.foldr_cons, List.length_cons]
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have := aux (verts G) hdeg_le
    simpa [verts] using this
  have h2e := two_mul_edgeCount_eq_sumDeg G
  have hcomm : G.n * (2 * ((G.n - 1) / 2)) = 2 * (G.n * ((G.n - 1) / 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm G.n 2, Nat.mul_assoc]
  omega

/-- Theorem 4: Universal upper bound `e(n, 2) <= n * ((n - 1) / 2) + 1` for ALL `n`. -/
theorem erdos600_two_upper_bound (n : Nat) :
    Erdos600Prop n (n * ((n - 1) / 2) + 1) 2 := by
  intro G hn he htri
  by_cases hex : HasEdgeInRTriangles G 2
  · exact hex
  · exfalso
    have h1 : ∀ u v : Nat, u < G.n → v < G.n → G.adj u v = true → triCount G u v = 1 := by
      intro u v hu hv hadj
      have hge1 : 1 ≤ triCount G u v := htri u v hu hv hadj
      have hlt2 : triCount G u v < 2 := by
        by_cases h2 : 2 ≤ triCount G u v
        · exfalso
          by_cases hlt : u < v
          · exact hex ⟨u, v, hu, hv, hlt, hadj, h2⟩
          · have hgt : v < u := by
              by_cases heq : u = v
              · subst heq; rw [G.loopless u] at hadj; cases hadj
              · omega
            have hsym_tri : triCount G v u = triCount G u v := by
              dsimp only [triCount]
              congr 1; apply List.filter_congr; intro w _; exact Bool.and_comm _ _
            exact hex ⟨v, u, hv, hu, hgt, by rw [G.symm]; exact hadj, by rw [hsym_tri]; exact h2⟩
        · omega
      omega
    have hbound := erdos600_linear_triangle_deg_bound G h1
    rw [hn] at hbound
    omega

/-- Complete graph `K_n` on vertices `0, 1, ..., n - 1`. -/
def completeGraph (n : Nat) : SimpleGraphN where
  n := n
  adj u v := decide (u < n) && decide (v < n) && decide (u ≠ v)
  symm u v := by
    by_cases h1 : u < n <;> by_cases h2 : v < n <;> by_cases h3 : u = v <;>
      simp [h1, h2, h3, Ne.symm]
  loopless u := by simp

/-- Helper: removing two distinct elements `u, v` from a `Nodup` list drops its length by 2. -/
theorem filter_ne_two_len (L : List Nat) {u v : Nat}
    (hnd : L.Nodup) (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    (L.filter (fun w => decide (u ≠ w) && decide (v ≠ w))).length + 2 = L.length := by
  have hdrop : ∀ (K : List Nat) (x : Nat), K.Nodup → x ∈ K →
      (K.filter (fun w => decide (w ≠ x))).length + 1 = K.length := by
    intro K x hK hx
    induction K with
    | nil => simp at hx
    | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hK
        by_cases hax : a = x
        · subst hax
          have hkeep : as.filter (fun w => decide (w ≠ a)) = as := by
            apply List.filter_eq_self.mpr; intro w hw; simp [show w ≠ a from fun h => ha (h ▸ hw)]
          have hdec : decide (a ≠ a) = false := by simp
          simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, hkeep, List.length_cons]
        · have hx_as : x ∈ as := by
            rcases List.mem_cons.mp hx with rfl | h
            · exact False.elim (hax rfl)
            · exact h
          have hdec : decide (a ≠ x) = true := by simp [hax]
          simp only [List.filter_cons, hdec, ite_true, List.length_cons]
          have := ih has hx_as; omega
  have heq : L.filter (fun w => decide (u ≠ w) && decide (v ≠ w)) =
      (L.filter (fun w => decide (w ≠ u))).filter (fun w => decide (w ≠ v)) := by
    rw [List.filter_filter]
    apply List.filter_congr; intro w _
    by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2, Ne.symm]
  rw [heq]
  have h1 := hdrop L u hnd hu
  have hnd1 : (L.filter (fun w => decide (w ≠ u))).Nodup := by
    have aux : ∀ K : List Nat, K.Nodup → (K.filter (fun w => decide (w ≠ u))).Nodup := by
      intro K hK; induction K with
      | nil => exact List.nodup_nil
      | cons a as ih =>
          have ⟨ha, has⟩ := List.nodup_cons.mp hK
          simp only [List.filter_cons]
          cases decide (a ≠ u)
          · exact ih has
          · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih has⟩
    exact aux L hnd
  have hv1 : v ∈ L.filter (fun w => decide (w ≠ u)) :=
    List.mem_filter.mpr ⟨hv, by simp [Ne.symm huv]⟩
  have h2 := hdrop (L.filter (fun w => decide (w ≠ u))) v hnd1 hv1
  omega

/-- Every edge of `K_n` lies in exact `n - 2` triangles. -/
theorem completeGraph_triCount (n u v : Nat) (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    triCount (completeGraph n) u v = n - 2 := by
  dsimp only [triCount, completeGraph, verts]
  have heq : (List.range n).filter (fun w =>
      (decide (u < n) && decide (w < n) && decide (u ≠ w)) &&
      (decide (v < n) && decide (w < n) && decide (v ≠ w))) =
      (List.range n).filter (fun w => decide (u ≠ w) && decide (v ≠ w)) := by
    apply List.filter_congr; intro w hw
    have hw_lt : w < n := List.mem_range.mp hw
    simp [hu, hv, hw_lt]
  rw [heq]
  have h := filter_ne_two_len (List.range n) List.nodup_range
    (List.mem_range.mpr hu) (List.mem_range.mpr hv) huv
  have hlen : (List.range n).length = n := by simp
  omega

/-- Theorem 5: For ALL `r >= 1`, `K_{r+2}` has every edge in exact `r` triangles
and `2 * edgeCount (K_{r+2}) = (r + 2) * (r + 1)`, proving
`¬ Erdos600Prop (r + 2) (edgeCount (K_{r+2})) (r + 1)`. -/
theorem erdos600_complete_graph_lower (r : Nat) (hr : 1 ≤ r) :
    2 * edgeCount (completeGraph (r + 2)) = (r + 2) * (r + 1) ∧
    ¬ Erdos600Prop (r + 2) (edgeCount (completeGraph (r + 2))) (r + 1) := by
  constructor
  · rw [two_mul_edgeCount_eq_sumDeg]
    dsimp only [sumDeg]
    have hdeg_all : ∀ u ∈ verts (completeGraph (r + 2)), deg (completeGraph (r + 2)) u = r + 1 := by
      intro u hu
      have hu_lt : u < r + 2 := List.mem_range.mp hu
      dsimp only [deg, completeGraph, verts]
      have heq : (List.range (r + 2)).filter (fun v =>
          decide (u < r + 2) && decide (v < r + 2) && decide (u ≠ v)) =
          (List.range (r + 2)).filter (fun v => decide (v ≠ u)) := by
        apply List.filter_congr; intro v hv
        have hv_lt : v < r + 2 := List.mem_range.mp hv
        by_cases huv : v = u <;> simp [hu_lt, hv_lt, huv, Ne.symm]
      rw [heq]
      have hdrop : ∀ (K : List Nat) (x : Nat), K.Nodup → x ∈ K →
          (K.filter (fun w => decide (w ≠ x))).length + 1 = K.length := by
        intro K x hK hx
        induction K with
        | nil => simp at hx
        | cons a as ih =>
            have ⟨ha, has⟩ := List.nodup_cons.mp hK
            by_cases hax : a = x
            · subst hax
              have hkeep : as.filter (fun w => decide (w ≠ a)) = as := by
                apply List.filter_eq_self.mpr; intro w hw; simp [show w ≠ a from fun h => ha (h ▸ hw)]
              have hdec : decide (a ≠ a) = false := by simp
              simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, hkeep, List.length_cons]
            · have hx_as : x ∈ as := by
                rcases List.mem_cons.mp hx with rfl | h
                · exact False.elim (hax rfl)
                · exact h
              have hdec : decide (a ≠ x) = true := by simp [hax]
              simp only [List.filter_cons, hdec, ite_true, List.length_cons]
              have := ih has hx_as; omega
      have h := hdrop (List.range (r + 2)) u List.nodup_range hu
      have hlen : (List.range (r + 2)).length = r + 2 := by simp
      omega
    have hfold_const : ∀ L : List Nat, (∀ u ∈ L, deg (completeGraph (r + 2)) u = r + 1) →
        L.foldr (fun u acc => deg (completeGraph (r + 2)) u + acc) 0 = L.length * (r + 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons u us ih =>
          have hu := hL u (by simp)
          have hus := ih (fun w hw => hL w (by simp [hw]))
          simp only [List.foldr_cons, List.length_cons, hu, hus]
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have := hfold_const (verts (completeGraph (r + 2))) hdeg_all
    simpa [verts, completeGraph] using this
  · intro hprop
    have htri : EveryEdgeInTriangle (completeGraph (r + 2)) := by
      intro u v hu hv hadj
      change (decide (u < r + 2) && decide (v < r + 2) && decide (u ≠ v)) = true at hadj
      have hne : u ≠ v := of_decide_eq_true (Bool.and_eq_true_iff.mp hadj).2
      rw [completeGraph_triCount (r + 2) u v hu hv hne]
      omega
    obtain ⟨u, v, hu, hv, huv, _, hr1⟩ := hprop (completeGraph (r + 2)) rfl (Nat.le_refl _) htri
    rw [completeGraph_triCount (r + 2) u v hu hv (by omega)] at hr1
    omega

/-- Theorem 6: Exact small values `e(3, 2) = 4` and `e(7, 2) <= 22`
(plus `bowtie5`: 6 edges on 5 vertices with every edge in exact 1 triangle, so `e(5, 2) >= 7`). -/
def bowtie5 : SimpleGraphN where
  n := 5
  adj u v :=
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
    (u == 1 && (v == 0 || v == 2)) ||
    (u == 2 && (v == 0 || v == 1)) ||
    (u == 3 && (v == 0 || v == 4)) ||
    (u == 4 && (v == 0 || v == 3))
  symm u v := by
    by_cases hu : u < 5 <;> by_cases hv : v < 5
    · match u, v with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
    · have : ∀ x : Nat, ¬ x < 5 → (x == 0) = false ∧ (x == 1) = false ∧
          (x == 2) = false ∧ (x == 3) = false ∧ (x == 4) = false := by
        intro x hx; simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 by omega,
          show x ≠ 3 by omega, show x ≠ 4 by omega]
      have ⟨h0, h1, h2, h3, h4⟩ := this v hv; simp [h0, h1, h2, h3, h4]
    · have : ∀ x : Nat, ¬ x < 5 → (x == 0) = false ∧ (x == 1) = false ∧
          (x == 2) = false ∧ (x == 3) = false ∧ (x == 4) = false := by
        intro x hx; simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 by omega,
          show x ≠ 3 by omega, show x ≠ 4 by omega]
      have ⟨h0, h1, h2, h3, h4⟩ := this u hu; simp [h0, h1, h2, h3, h4]
    · have : ∀ x : Nat, ¬ x < 5 → (x == 0) = false ∧ (x == 1) = false ∧
          (x == 2) = false ∧ (x == 3) = false ∧ (x == 4) = false := by
        intro x hx; simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 by omega,
          show x ≠ 3 by omega, show x ≠ 4 by omega]
      have ⟨h0, h1, h2, h3, h4⟩ := this u hu
      have ⟨k0, k1, k2, k3, k4⟩ := this v hv
      simp [h0, h1, h2, h3, h4, k0, k1, k2, k3, k4]
  loopless u := by
    by_cases hu : u < 5
    · match u with | 0 | 1 | 2 | 3 | 4 => rfl
    · simp [show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
            show u ≠ 3 by omega, show u ≠ 4 by omega]

theorem erdos600_small_exact :
    Erdos600Prop 3 4 2 ∧
    ¬ Erdos600Prop 3 3 2 ∧
    Erdos600Prop 7 22 2 ∧
    ¬ Erdos600Prop 5 6 2 := by
  refine ⟨by have := erdos600_two_upper_bound 3; simpa using this, ?_,
          by have := erdos600_two_upper_bound 7; simpa using this, ?_⟩
  · have ⟨_, hnot⟩ := erdos600_complete_graph_lower 1 (by decide)
    have h3 : edgeCount (completeGraph 3) = 3 := by decide
    rwa [h3] at hnot
  · intro hprop
    have h6 : edgeCount bowtie5 = 6 := by decide
    have htri : EveryEdgeInTriangle bowtie5 := by
      intro u v hu hv hadj
      match u, v with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
          first | exact (by decide) | (cases hadj)
    obtain ⟨u, v, hu, hv, huv, hadj, h2⟩ := hprop bowtie5 rfl (by omega) htri
    have hlt2 : triCount bowtie5 u v < 2 := by
      match u, v with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
          first | exact (by decide) | (cases hadj)
    omega

#print axioms erdos600_mono
#print axioms erdos600_e_one_exact
#print axioms two_mul_edgeCount_eq_sumDeg
#print axioms erdos600_linear_triangle_deg_bound
#print axioms erdos600_two_upper_bound
#print axioms erdos600_complete_graph_lower
#print axioms erdos600_small_exact

end Erdos600
