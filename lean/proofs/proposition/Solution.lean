import Target

private noncomputable def cdso9236 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  Finset.sum G.edgeFinset fun e =>
    Sym2.lift
      ⟨fun u v =>
          Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
            max (G.degree u : ℝ) (G.degree v : ℝ),
        fun u v => by
          dsimp
          rw [add_comm, max_comm]⟩ e

private noncomputable def cyc9236 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ s : Finset (Sym2 (Fin n)),
    s ⊆ G.edgeFinset ∧ s.card = k ∧ (G.deleteEdges s).IsAcyclic}

private lemma cdso9236_congr_dec {n : ℕ} (G : SimpleGraph (Fin n))
    (d1 d2 : DecidableRel G.Adj) :
    @cdso9236 n G d1 = @cdso9236 n G d2 := by
  have h : d1 = d2 := Subsingleton.elim d1 d2
  subst h
  rfl

private lemma cyc9236_congr_dec {n : ℕ} (G : SimpleGraph (Fin n))
    (d1 d2 : DecidableRel G.Adj) :
    @cyc9236 n G d1 = @cyc9236 n G d2 := by
  have h : d1 = d2 := Subsingleton.elim d1 d2
  subst h
  rfl

private lemma isAcyclic_sup_single_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} (huv : ¬ G.Reachable u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
  have hH_adj : ∀ x y : V, H.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y
    simp only [H, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h1 | h2, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
  have hwalk : ∀ {a b : V} (p : H.Walk a b), s(u, v) ∉ p.edges → G.Reachable a b := by
    intro a b p hp
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a c b hac p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
      have hGac : G.Adj a c := by
        rcases (hH_adj a c).mp hac with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd rfl hp.1
        · exact absurd Sym2.eq_swap hp.1
      exact hGac.reachable.trans (ih hp.2)
  have hsplit : ∀ {x y : V} (p : H.Walk x y), p.edges.Nodup → s(u, v) ∈ p.edges →
      (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x z y hxz p ih =>
      intro hnd hmem'
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem'
      rcases hmem' with heq | hmem_tail
      · have htail : G.Reachable z y := hwalk p (by rw [heq]; exact hnd.1)
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨SimpleGraph.Reachable.refl _, htail⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl _, htail⟩
      · have hGxz : G.Adj x z := by
          rcases (hH_adj x z).mp hxz with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact absurd hmem_tail hnd.1
          · exact absurd (by simpa [Sym2.eq_swap] using hmem_tail) hnd.1
        rcases ih hnd.2 hmem_tail with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hGxz.reachable.trans h1, h2⟩
        · exact Or.inr ⟨hGxz.reachable.trans h1, h2⟩
  intro a c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans h2.symm) huv
    · exact absurd (h2.trans h1) huv
  · have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have heH : e ∈ H.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at heH ⊢
        rcases (hH_adj x y).mp heH with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd he hmem
        · exact absurd (by simpa [Sym2.eq_swap] using he) hmem
    exact hG (c.transfer G hsub) (hc.transfer hsub)

private lemma card_edgeFinset_le_of_isAcyclic {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V),
      Fintype.card (Sym2 V) - (@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)).card = k →
      G.IsAcyclic →
      (@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)).card + 1 ≤ Fintype.card V by
    have hcard_eq : G.edgeFinset.card = (@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)).card := by
      congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [hcard_eq]
    exact h _ G rfl hG
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G hk hAcyc
    have hcard_eq : (@SimpleGraph.edgeFinset V G (Fintype.ofFinite _)).card = G.edgeFinset.card := by
      congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [hcard_eq] at hk ⊢
    by_cases hconn : G.Connected
    · have htree : G.IsTree := ⟨hconn, hAcyc⟩
      exact le_of_eq htree.card_edgeFinset
    · have hnotpre : ¬ G.Preconnected := fun hp => hconn ⟨hp⟩
      simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
      let H := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hH_acyc : H.IsAcyclic := isAcyclic_sup_single_edge hAcyc huv
      have hnotmem : s(u, v) ∉ G.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact fun hadj => huv hadj.reachable
      have hH_edges : H.edgeFinset = insert s(u, v) G.edgeFinset := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert]
        induction e using Sym2.ind with
        | _ x y =>
          simp only [H, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro (h | ⟨h1 | h2, _⟩)
            · exact Or.inr h
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
            · exact Or.inl h
      have hH_card : H.edgeFinset.card = G.edgeFinset.card + 1 := by
        rw [hH_edges, Finset.card_insert_of_notMem hnotmem]
      have hH_card_eq : (@SimpleGraph.edgeFinset V H (Fintype.ofFinite _)).card = H.edgeFinset.card := by
        congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
      have hle_tot : H.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have hk' : Fintype.card (Sym2 V) - (@SimpleGraph.edgeFinset V H (Fintype.ofFinite _)).card < k := by
        rw [hH_card_eq]; omega
      have hrec := ih _ hk' H rfl hH_acyc
      rw [hH_card_eq] at hrec
      omega

private lemma deleteEdges_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges s).Adj] :
    (G.deleteEdges s).edgeFinset = G.edgeFinset \ s := by
  ext e
  simp [SimpleGraph.mem_edgeFinset]

private lemma card_edgeFinset_eq_seven {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcyc : cyc9236 G = 2) :
    G.edgeFinset.card = 7 := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ s : Finset (Sym2 (Fin 6)),
    s ⊆ G.edgeFinset ∧ s.card = k ∧ (G.deleteEdges s).IsAcyclic}
  have hS_ne : S.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, Finset.Subset.refl _, rfl, ?_⟩
    have hbot : G.deleteEdges (G.edgeFinset : Set (Sym2 (Fin 6))) = ⊥ := by
      ext u v
      simp
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot
  have h2_mem : 2 ∈ S := by
    rw [← hcyc]
    exact Nat.sInf_mem hS_ne
  obtain ⟨s, hs_sub, hs_card, hs_acyc⟩ := h2_mem
  have hle5 : (G.deleteEdges s).edgeFinset.card + 1 ≤ 6 := by
    simpa using card_edgeFinset_le_of_isAcyclic (G.deleteEdges s) hs_acyc
  have hdel_card : (G.deleteEdges s).edgeFinset.card = G.edgeFinset.card - s.card := by
    rw [deleteEdges_edgeFinset, Finset.card_sdiff, Finset.inter_eq_left.mpr hs_sub]
  have hle7 : G.edgeFinset.card ≤ 7 := by
    have hsc : s.card ≤ G.edgeFinset.card := Finset.card_le_card hs_sub
    omega
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card = 5 := by
    have := hTtree.card_edgeFinset
    simp only [Fintype.card_fin] at this
    omega
  have hTsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  let sT : Finset (Sym2 (Fin 6)) := G.edgeFinset \ T.edgeFinset
  have hsT_sub : sT ⊆ G.edgeFinset := Finset.sdiff_subset
  have hdelT : G.deleteEdges (sT : Set (Sym2 (Fin 6))) = T := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, sT, Finset.mem_sdiff,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨hGuv, hnot⟩
      by_contra hTuv
      exact hnot ⟨hGuv, hTuv⟩
    · intro hTuv
      exact ⟨hTG hTuv, fun ⟨_, hnot⟩ => hnot hTuv⟩
  have hsT_mem : sT.card ∈ S := by
    refine ⟨sT, hsT_sub, rfl, ?_⟩
    rw [hdelT]
    exact hTtree.isAcyclic
  have h2_le : 2 ≤ sT.card := by
    rw [← hcyc]
    exact Nat.sInf_le hsT_mem
  have hsT_card : sT.card = G.edgeFinset.card - 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hTcard]
  omega

private def adjG0 (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
  (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
  (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)

private def G0 : SimpleGraph (Fin 6) where
  Adj := adjG0
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [adjG0]⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all [adjG0]⟩

private instance : DecidableRel G0.Adj := fun u v => by
  unfold G0 adjG0
  infer_instance

private lemma G0_connected : G0.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 6, G0.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : G0.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : G0.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : G0.Adj 0 3)
    · exact (SimpleGraph.Adj.reachable (by decide : G0.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : G0.Adj 2 4))
    · exact (SimpleGraph.Adj.reachable (by decide : G0.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G0.Adj 3 5))
  exact (h0 u).symm.trans (h0 v)

private lemma G0_edgeFinset_card : G0.edgeFinset.card = 7 := by decide

private lemma G0_cyc : cyc9236 G0 = 2 := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ s : Finset (Sym2 (Fin 6)),
    s ⊆ G0.edgeFinset ∧ s.card = k ∧ (G0.deleteEdges s).IsAcyclic}
  have h2_mem : 2 ∈ S := by
    let s0 : Finset (Sym2 (Fin 6)) := {s(0, 2), s(0, 3)}
    refine ⟨s0, by decide, by decide, ?_⟩
    let T := G0.deleteEdges (s0 : Set (Sym2 (Fin 6)))
    have hT_conn : T.Connected := by
      refine ⟨fun u v => ?_⟩
      have h1 : ∀ w : Fin 6, T.Reachable 1 w := by
        intro w
        have h10 : T.Adj 1 0 := by simp [T, s0, G0, adjG0]
        have h12 : T.Adj 1 2 := by simp [T, s0, G0, adjG0]
        have h13 : T.Adj 1 3 := by simp [T, s0, G0, adjG0]
        have h24 : T.Adj 2 4 := by simp [T, s0, G0, adjG0]
        have h35 : T.Adj 3 5 := by simp [T, s0, G0, adjG0]
        fin_cases w
        · exact h10.reachable
        · exact SimpleGraph.Reachable.refl 1
        · exact h12.reachable
        · exact h13.reachable
        · exact h12.reachable.trans h24.reachable
        · exact h13.reachable.trans h35.reachable
      exact (h1 u).symm.trans (h1 v)
    have hT_card : Nat.card T.edgeSet + 1 = Nat.card (Fin 6) := by
      have h1 : T.edgeFinset.card = 5 := by
        rw [deleteEdges_edgeFinset]
        decide
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have h2 : Fintype.card T.edgeSet = T.edgeFinset.card := by
        rw [← Set.toFinset_card]
        rfl
      rw [h2, h1]
    exact ((SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr ⟨hT_conn, hT_card⟩).isAcyclic
  have hle : cyc9236 G0 ≤ 2 := Nat.sInf_le h2_mem
  have hge : 2 ≤ cyc9236 G0 := by
    refine le_csInf ⟨2, h2_mem⟩ ?_
    rintro k ⟨s, hs_sub, rfl, hs_acyc⟩
    have hle5 : (G0.deleteEdges s).edgeFinset.card + 1 ≤ 6 := by
      simpa using card_edgeFinset_le_of_isAcyclic (G0.deleteEdges s) hs_acyc
    have hdel_card : (G0.deleteEdges s).edgeFinset.card = G0.edgeFinset.card - s.card := by
      rw [deleteEdges_edgeFinset, Finset.card_sdiff, Finset.inter_eq_left.mpr hs_sub]
    have hsc : s.card ≤ G0.edgeFinset.card := Finset.card_le_card hs_sub
    have h7 := G0_edgeFinset_card
    omega
  omega

private lemma G0_cdso : cdso9236 G0 = 5 * Real.sqrt 2 + 2 * Real.sqrt 10 / 3 := by
  have hdeg0 : G0.degree 0 = 3 := by decide
  have hdeg1 : G0.degree 1 = 3 := by decide
  have hdeg2 : G0.degree 2 = 3 := by decide
  have hdeg3 : G0.degree 3 = 3 := by decide
  have hdeg4 : G0.degree 4 = 1 := by decide
  have hdeg5 : G0.degree 5 = 1 := by decide
  have hedges : G0.edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4), s(3, 5)} := by
    decide
  unfold cdso9236
  rw [hedges]
  have hsum :
      Finset.sum ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4), s(3, 5)} :
          Finset (Sym2 (Fin 6)))
        (fun e => Sym2.lift
          ⟨fun u v => Real.sqrt ((G0.degree u : ℝ) ^ 2 + (G0.degree v : ℝ) ^ 2) /
              max (G0.degree u : ℝ) (G0.degree v : ℝ),
            fun u v => by dsimp; rw [add_comm, max_comm]⟩ e) =
      (Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) / max (3 : ℝ) 3) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) / max (3 : ℝ) 3) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) / max (3 : ℝ) 3) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) / max (3 : ℝ) 3) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) / max (3 : ℝ) 3) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 1 ^ 2) / max (3 : ℝ) 1) +
      (Real.sqrt ((3 : ℝ) ^ 2 + 1 ^ 2) / max (3 : ℝ) 1) := by
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Sym2.lift_mk, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4, hdeg5, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  rw [hsum]
  have hmax33 : max (3 : ℝ) 3 = 3 := by norm_num
  have hmax31 : max (3 : ℝ) 1 = 3 := by norm_num
  have hsq18 : Real.sqrt ((3 : ℝ) ^ 2 + 3 ^ 2) = 3 * Real.sqrt 2 := by
    have h1 : (3 : ℝ) ^ 2 + 3 ^ 2 = 3 ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq10 : Real.sqrt ((3 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt 10 := by
    congr 1; norm_num
  rw [hmax33, hmax31, hsq18, hsq10]
  ring

private lemma cdso_upper_of_deg_two_three {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = 7)
    (hdeg : ∀ v : Fin 6, G.degree v = 2 ∨ G.degree v = 3) :
    cdso9236 G ≤ 3 * Real.sqrt 2 + 4 * Real.sqrt 13 / 3 := by
  classical
  let V3 : Finset (Fin 6) := Finset.univ.filter (fun v => G.degree v = 3)
  have hsum_deg : ∑ v : Fin 6, G.degree v = 14 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard]
  have hV3_card : V3.card = 2 := by
    have hsplit : ∑ v : Fin 6, G.degree v = ∑ v : Fin 6, (2 + if G.degree v = 3 then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases hdeg v with h2 | h3
      · simp [h2]
      · simp [h3]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_boole] at hsplit
    change ∑ v : Fin 6, G.degree v = 6 * 2 + V3.card at hsplit
    omega
  obtain ⟨a, b, hab, hV3_eq⟩ := Finset.card_eq_two.mp hV3_card
  have ha3 : G.degree a = 3 := by
    have : a ∈ V3 := by rw [hV3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hb3 : G.degree b = 3 := by
    have : b ∈ V3 := by rw [hV3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hnotV3 : ∀ v : Fin 6, v ≠ a → v ≠ b → G.degree v = 2 := by
    intro v hva hvb
    rcases hdeg v with h2 | h3
    · exact h2
    · have hv : v ∈ V3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩
      rw [hV3_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl hva
      · exact absurd rfl hvb
  let E23 : Finset (Sym2 (Fin 6)) :=
    G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun u v => G.degree u ≠ G.degree v,
        fun u v => by dsimp; exact propext ne_comm⟩ e)
  have hE23_ge : 4 ≤ E23.card := by
    let Ea := (G.neighborFinset a).erase b |>.image (fun v => s(a, v))
    let Eb := (G.neighborFinset b).erase a |>.image (fun v => s(b, v))
    have hEa_card : 2 ≤ Ea.card := by
      have hinj : Set.InjOn (fun v : Fin 6 => s(a, v)) ((G.neighborFinset a).erase b) := by
        intro x _ y _ hxy
        rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [Finset.card_image_of_injOn hinj]
      have h1 : (G.neighborFinset a).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ha3]
      have h3 : (G.neighborFinset a).card - 1 ≤ ((G.neighborFinset a).erase b).card :=
        Finset.pred_card_le_card_erase
      omega
    have hEb_card : 2 ≤ Eb.card := by
      have hinj : Set.InjOn (fun v : Fin 6 => s(b, v)) ((G.neighborFinset b).erase a) := by
        intro x _ y _ hxy
        rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [Finset.card_image_of_injOn hinj]
      have h1 : (G.neighborFinset b).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hb3]
      have h3 : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase a).card :=
        Finset.pred_card_le_card_erase
      omega
    have hEa_sub : Ea ⊆ E23 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
      have hadj : G.Adj a v := (SimpleGraph.mem_neighborFinset G a v).mp (Finset.mem_erase.mp hv).2
      have hva : v ≠ a := hadj.ne.symm
      have hv2 : G.degree v = 2 := hnotV3 v hva hvb
      rw [Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      simp [ha3, hv2]
    have hEb_sub : Eb ⊆ E23 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
      have hva : v ≠ a := (Finset.mem_erase.mp hv).1
      have hadj : G.Adj b v := (SimpleGraph.mem_neighborFinset G b v).mp (Finset.mem_erase.mp hv).2
      have hvb : v ≠ b := hadj.ne.symm
      have hv2 : G.degree v = 2 := hnotV3 v hva hvb
      rw [Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      simp [hb3, hv2]
    have hdisj : Disjoint Ea Eb := by
      rw [Finset.disjoint_left]
      intro e hea heb
      rcases Finset.mem_image.mp hea with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp heb with ⟨v, hv, heq⟩
      have hva : v ≠ a := (Finset.mem_erase.mp hv).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab rfl
      · exact hva rfl
    have hunion : Ea ∪ Eb ⊆ E23 := Finset.union_subset hEa_sub hEb_sub
    have hcard_u : (Ea ∪ Eb).card = Ea.card + Eb.card := Finset.card_union_of_disjoint hdisj
    have := Finset.card_le_card hunion
    omega
  let f : Sym2 (Fin 6) → ℝ := fun e =>
    Sym2.lift
      ⟨fun u v => Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
          max (G.degree u : ℝ) (G.degree v : ℝ),
        fun u v => by dsimp; rw [add_comm, max_comm]⟩ e
  have hterm_eq : ∀ e ∈ G.edgeFinset,
      (e ∈ E23 → f e = Real.sqrt 13 / 3) ∧ (e ∉ E23 → f e = Real.sqrt 2) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro he23
        have hne : G.degree u ≠ G.degree v := by
          have := (Finset.mem_filter.mp he23).2
          simpa using this
        dsimp [f]
        rcases hdeg u with hu | hu <;> rcases hdeg v with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · rw [hu, hv]; norm_num
        · rw [hu, hv]; norm_num
        · exact absurd (hu.trans hv.symm) hne
      · intro hnot23
        have heq : G.degree u = G.degree v := by
          by_contra hne
          apply hnot23
          exact Finset.mem_filter.mpr ⟨he, by simpa using hne⟩
        dsimp [f]
        rcases hdeg u with hu | hu
        · rw [← heq, hu]
          have h1 : ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 2 ^ 2 * 2 := by norm_num
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          norm_num
        · rw [← heq, hu]
          have h1 : ((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) ^ 2 = 3 ^ 2 * 2 := by norm_num
          rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          norm_num
  have hE23_sub : E23 ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hsplit_sum : cdso9236 G =
      Finset.sum E23 f + Finset.sum (G.edgeFinset \ E23) f := by
    unfold cdso9236
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE23_sub]
  have hsum1 : Finset.sum E23 f = (E23.card : ℝ) * (Real.sqrt 13 / 3) := by
    rw [Finset.sum_congr rfl (fun e he => (hterm_eq e (hE23_sub he)).1 he),
      Finset.sum_const, nsmul_eq_mul]
  have hsum2 : Finset.sum (G.edgeFinset \ E23) f =
      ((G.edgeFinset \ E23).card : ℝ) * Real.sqrt 2 := by
    rw [Finset.sum_congr rfl (fun e he =>
        (hterm_eq e (Finset.sdiff_subset he)).2 (Finset.mem_sdiff.mp he).2),
      Finset.sum_const, nsmul_eq_mul]
  have hcard_diff : (G.edgeFinset \ E23).card = 7 - E23.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE23_sub, hcard]
  have hE23_le7 : E23.card ≤ 7 := by
    rw [← hcard]; exact Finset.card_le_card hE23_sub
  rw [hsplit_sum, hsum1, hsum2, hcard_diff]
  have hcast : ((7 - E23.card : ℕ) : ℝ) = 7 - (E23.card : ℝ) := by
    rw [Nat.cast_sub hE23_le7]; norm_num
  rw [hcast]
  have hcmp : Real.sqrt 13 / 3 ≤ Real.sqrt 2 := by
    have h1 : (Real.sqrt 13 / 3) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg 2]
  have hE23_geR : (4 : ℝ) ≤ (E23.card : ℝ) := by exact_mod_cast hE23_ge
  nlinarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  classical
  let : Fintype (SimpleGraph (Fin 6)) := Fintype.ofFinite _
  let S : Finset (SimpleGraph (Fin 6)) :=
    Finset.univ.filter (fun H => H.Connected ∧ @cyc9236 6 H (Classical.decRel _) = 2)
  have hG0_mem : G0 ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, G0_connected, ?_⟩
    rw [cyc9236_congr_dec G0 (Classical.decRel _) (inferInstance : DecidableRel G0.Adj)]
    exact G0_cyc
  obtain ⟨Gstar, hGstar_mem, hGstar_max⟩ :=
    Finset.exists_max_image S (fun H => @cdso9236 6 H (Classical.decRel _)) ⟨G0, hG0_mem⟩
  have hGstar_conn : Gstar.Connected := (Finset.mem_filter.mp hGstar_mem).2.1
  have hGstar_cyc : @cyc9236 6 Gstar (Classical.decRel _) = 2 := (Finset.mem_filter.mp hGstar_mem).2.2
  have hGstar_is_max :
      ∀ (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj],
        H.Connected → cyc9236 H = 2 →
          cdso9236 H ≤ @cdso9236 6 Gstar (Classical.decRel _) := by
    intro H dH hHc hHcyc
    have hHmem : H ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hHc, ?_⟩
      rw [cyc9236_congr_dec H (Classical.decRel _) dH]
      exact hHcyc
    have hle := hGstar_max H hHmem
    rw [cdso9236_congr_dec H dH (Classical.decRel _)]
    exact hle
  have hdeg_bounds :=
    @hprop 6 2 (by omega) (by omega) Gstar (Classical.decRel _)
      hGstar_conn hGstar_cyc hGstar_is_max
  obtain ⟨lo, hi, ⟨hlo_val, hlo_min⟩, ⟨hhi_val, hhi_max⟩⟩ := hdeg_bounds
  have hdeg23 : ∀ v : Fin 6,
      (@SimpleGraph.degree (Fin 6) Gstar v _) = 2 ∨
      (@SimpleGraph.degree (Fin 6) Gstar v _) = 3 := by
    intro v
    have h1 := hlo_min v
    have h2 := hhi_max v
    omega
  have hupper : @cdso9236 6 Gstar (Classical.decRel _) ≤ 3 * Real.sqrt 2 + 4 * Real.sqrt 13 / 3 :=
    @cdso_upper_of_deg_two_three Gstar (Classical.decRel _)
      (@card_edgeFinset_eq_seven Gstar (Classical.decRel _) hGstar_conn hGstar_cyc) hdeg23
  have hlower : 5 * Real.sqrt 2 + 2 * Real.sqrt 10 / 3 ≤ @cdso9236 6 Gstar (Classical.decRel _) := by
    rw [← G0_cdso]
    exact hGstar_is_max G0 G0_connected G0_cyc
  have hcontra : 3 * Real.sqrt 2 + Real.sqrt 10 ≤ 2 * Real.sqrt 13 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hprod : Real.sqrt 2 * Real.sqrt 10 = 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have h20 : (2 : ℝ) * 10 = 2 ^ 2 * 5 := by norm_num
    rw [h20, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq_ineq : (3 * Real.sqrt 2 + Real.sqrt 10) ^ 2 ≤ (2 * Real.sqrt 13) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 10, Real.sqrt_nonneg 13]
  have h24 : 12 * Real.sqrt 5 ≤ 24 := by
    nlinarith [hsq2, hsq10, hsq13, hprod, hsq_ineq]
  nlinarith [Real.sqrt_nonneg 5, hsq5, h24]
