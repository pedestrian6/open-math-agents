import FormalConjectures.ErdosProblems.«934»

-- Problem: Erdős Problem 934 — ccjk conjecture false
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/934.lean:158 (declaration Erdos934.erdos_934.variants.ccjk_conjecture_false)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open SimpleGraph Finset

theorem mem_big (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 4) (hE : 1000 ≤ G.edgeSet.ncard) :
    Erdos934.HasFarEdges G 3 := by
  classical
  have hd : ∀ v, (G.neighborFinset v).card ≤ 4 := fun v => by
    simpa [← Set.ncard_coe_finset] using hdeg v
  have hEc : 1000 ≤ #G.edgeFinset := by rwa [← Set.ncard_coe_finset, coe_edgeFinset]
  obtain ⟨e, he⟩ : G.edgeFinset.Nonempty := card_pos.1 (by omega)
  induction e using Sym2.ind with
  | _ u v =>
  let N : Finset (Fin n) → Finset (Fin n) := fun s => s ∪ s.biUnion fun a => G.neighborFinset a
  have hN : ∀ s, (N s).card ≤ s.card * 5 := fun s => (card_union_le _ _).trans (by
    have := card_biUnion_le_card_mul s (fun a => G.neighborFinset a) 4 fun a _ => hd a
    omega)
  have hB := (hN (N {u, v})).trans (Nat.mul_le_mul_right 5 ((hN {u, v}).trans
    (Nat.mul_le_mul_right 5 card_le_two)))
  obtain ⟨f, hf⟩ : (G.edgeFinset \ ((N (N {u, v})).biUnion fun a => G.incidenceFinset a)).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff (((N (N {u, v})).biUnion fun a => G.incidenceFinset a)) G.edgeFinset
    have := card_biUnion_le_card_mul (N (N {u, v})) (fun a => G.incidenceFinset a) 4 fun a _ => by
      simpa [card_incidenceFinset_eq_degree, ← card_neighborFinset_eq_degree] using hd a
    omega
  induction f using Sym2.ind with
  | _ w x =>
  simp only [mem_sdiff, mem_biUnion, mem_edgeFinset, mem_edgeSet, not_exists, not_and,
    mem_incidenceFinset] at hf he
  refine ⟨u, v, w, x, he, hf.1, ?_⟩
  have hb : ∀ b ∈ ({w, x} : Set (Fin n)), b ∉ N (N {u, v}) := fun b hb hbB =>
    hf.2 b hbB ⟨hf.1, by simpa using hb⟩
  intro a ha b hbb
  have haS : a ∈ ({u, v} : Finset (Fin n)) := by simpa using ha
  have hbB := hb b hbb
  have h0 : ∀ s a, a ∈ s → a ∈ N s := fun _ _ => mem_union_left _
  have h1 : ∀ s a b, a ∈ s → G.Adj a b → b ∈ N s := fun s a b ha h =>
    mem_union_right _ (mem_biUnion.2 ⟨a, ha, by simpa using h⟩)
  suffices 2 < G.edist a b by exact_mod_cast Order.add_one_le_of_lt this
  refine two_lt_edist_iff.2 ⟨?_, ?_, Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_⟩
  · rintro rfl
    exact hbB (h0 _ _ (h0 _ _ haS))
  · exact fun h => hbB (h0 _ _ (h1 _ a b haS h))
  · rw [mem_commonNeighbors] at hc
    exact hbB (h1 _ c b (h1 _ a c haS hc.1) hc.2.symm)

def M (i : Fin 35) : ℕ := [7, 11, 19, 35, 67, 13, 21, 37, 69, 25, 41, 73, 49, 81, 97, 14, 22, 38, 70, 26, 42, 74, 50,
    82, 98, 28, 44, 76, 52, 84, 100, 56, 88, 104, 112].getD i 0

/-- Vertices are triples of a seven-element set. Disjoint triples are adjacent. -/
abbrev KG : SimpleGraph (Fin 35) := .fromRel fun i j => M i &&& M j = 0

def close (a b : Fin 35) : Bool :=
  let x := M a &&& M b
  x == 0 || (x &&& (x - 1)) != 0

lemma cs : ∀ a b : Fin 35, close a b = true →
    a = b ∨ KG.Adj a b ∨ ∃ c, KG.Adj a c ∧ KG.Adj c b := by
  decide +kernel

/-- Every two edges have endpoints at distance at most two. Enumerate the four neighbors
of each vertex, and use `close` as the decidable certificate for the two endpoints. -/
private theorem near_endpoints (u v w x : Fin 35) (huv : KG.Adj u v) (hwx : KG.Adj w x) :
    ∃ a ∈ ({u, v} : Set _), ∃ b ∈ ({w, x} : Set _), close a b = true := by
  let neighbors (u : Fin 35) := (List.finRange 35).filter fun v => decide (KG.Adj u v)
  have checked : (List.finRange 35).all (fun u => (neighbors u).all fun v =>
      (List.finRange 35).all fun w => (neighbors w).all fun x =>
        [u, v].any fun a => [w, x].any fun b => close a b) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, neighbors, List.mem_filter,
    decide_eq_true_eq, and_imp, List.any_eq_true] at checked
  obtain ⟨a, ha, b, hb, hc⟩ := checked u v huv w x hwx
  exact ⟨a, by simpa using ha, b, by simpa using hb, hc⟩

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.ccjk_conjecture_false := by
  intro H
  have h1 := H 4
  have hdeg : ∀ v, KG.degree v = 4 := by decide +kernel
  have h2 : 71 ≤ Erdos934.h 3 4 := by
    refine le_csInf ⟨1000, fun n G hdeg hE => mem_big n G hdeg hE⟩ fun m hm => ?_
    by_contra hlt
    obtain ⟨u, v, w, x, huv, hwx, h⟩ := hm 35 KG (fun v => by
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hdeg]) (by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      exact le_trans (by omega : m ≤ 70) (by decide +kernel))
    have nf : ∀ a b, close a b = true → ¬ ((3 : ℕ) : ℕ∞) ≤ KG.edist a b := fun a b hc h3 => by
      obtain ⟨h1, h2, h3⟩ := two_lt_edist_iff.1 (lt_of_lt_of_le (by norm_num) h3)
      rcases cs a b hc with h | h | ⟨c, hc1, hc2⟩
      · exact h1 h
      · exact h2 h
      · exact (Set.eq_empty_iff_forall_notMem.1 h3) c ((mem_commonNeighbors _).2 ⟨hc1, hc2.symm⟩)
    obtain ⟨a, ha, b, hb, hc⟩ := near_endpoints u v w x huv hwx
    exact nf a b hc (h a ha b hb)
  norm_num at h1
  omega
