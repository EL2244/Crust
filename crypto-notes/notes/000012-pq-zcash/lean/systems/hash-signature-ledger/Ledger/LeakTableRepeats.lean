import Ledger.LeakTable
/-! Proposition 1: the remaining sorts of handle, and when two of one sort are equal. -/
namespace PrunedLedger.LedgerResults
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ps : List (Entry U T)}
  {ω : K Tag Nat → Nat} {L ans} {n : T → T} {log : List (Ev U)}
local notation "E" => envT (U := U) S rs
theorem B_same (hP : P.Ok) (G : Log P E ω L ans n ps log) {e e' j j'} (he : e ∈ ps) (he' : e' ∈ ps)
    (hj : j < e.q.c P) (hj' : j' < e'.q.c P) (o : ¬ Opened n (e.op P E j).B)
    (s : Same n (e.op P E j).B (e'.op P E j').B) : e = e' ∧ j = j' := by
  obtain ⟨y, l, q⟩ := at_ne (S := S) (rs := rs) hP hj
  obtain ⟨y', l', q'⟩ := at_ne (S := S) (rs := rs) hP hj'
  have my : y ∈ e.at P E j := q ▸ .head _
  have a : ¬ Kn n (αOf e E y) := fun a => o (jobbed G.toPre (kn_θ G hP he my (kn_α G hP he my a))).B
  rw [B_eq, B_eq, q, q'] at s
  have s := G.fix.inj' a (List.cons.inj s.2).1
  obtain ⟨_, _, _, u⟩ := α_form (S := S) (rs := rs) e y
  obtain ⟨_, _, _, u'⟩ := α_form (S := S) (rs := rs) e' y'
  rw [u, u'] at s
  obtain ⟨rfl, i⟩ := co_inj G hP he he' (sm2.1 s).2.1
  have my' : (y'.1, y.2) ∈ e.at P E j' := by rw [q', show y.2 = y'.2 by omega]; exact .head _
  exact ⟨rfl, at_unique my my'⟩
theorem tx_same (hP : P.Ok) (G : Log P E ω L ans n ps log) {e e'} (he : e ∈ ps) (he' : e' ∈ ps)
    (o : ¬ Opened n ((e.eff P E).tx .h)) (s : Same n ((e.eff P E).tx .h) ((e'.eff P E).tx .h)) : e = e' := by
  rw [op_tx G.fix] at o
  simp only [not_forall] at o
  obtain ⟨a, m, k⟩ := o
  have : n a ∈ (e'.eff P E).args.map n := s.2 ▸ List.mem_map_of_mem (List.mem_append_right _ m)
  obtain ⟨b, mb, eb⟩ := List.mem_map.1 this
  rcases List.mem_append.1 mb with mb | mb
  · refine absurd ?_ k
    show (n a).IsW
    rw [← eb]
    simp only [nats, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at mb
    rcases mb with ((rfl | rfl | rfl | rfl) | rfl | ⟨_, _, rfl⟩) | rfl | ⟨_, _, rfl⟩ <;> exact G.fix.kw _
  · rw [eff_A] at m mb
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨j', -, rfl⟩ := List.mem_map.1 mb
    exact (A_inj G hP he he' (fun o => k (G.fix.known o)) (G.fix.inj' k eb.symm)).1
/-- Seeded words, with roles r below 8; the κ of a planned note (pk gives its address), the ak on a seeded β;
then γ, rk, B and rest of a group; then tx. -/
theorem leak_table_rep_rest (hP : P.Ok) (G : Log P E ω L ans n ps log) {e e'} (he : e ∈ ps) (he' : e' ∈ ps)
    {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (i i' : Nat) (pk : Entry U T → Nat → Nat → T) {j j' : Nat} (hj : j < e.q.c P) (hj' : j' < e'.q.c P) :
    Rep n (e.co E r i) (e'.co E r' i') (e = e' ∧ r = r' ∧ i = i') ∧
    Rep n (.h .own [e.co E r i, pk e r i]) (.h .own [e'.co E r' i', pk e' r' i']) (e = e' ∧ r = r' ∧ i = i') ∧
    Rep n (akOf E e.a (e.co E r i)) (akOf E e'.a (e'.co E r' i')) (e = e' ∧ r = r' ∧ i = i') ∧
    Rep n (e.γ P E j) (e'.γ P E j') (e = e' ∧ j = j') ∧ Rep n (e.op P E j).rk (e'.op P E j').rk (e = e' ∧ j = j') ∧
    Rep n (e.op P E j).B (e'.op P E j').B (e = e' ∧ j = j') ∧
    Rep n ((e.op P E j).rest .h) ((e'.op P E j').rest .h) (e = e' ∧ j = j') ∧
    Rep n ((e.eff P E).tx .h) ((e'.eff P E).tx .h) (e = e') := by
  have F := G.fix
  have c : n (e.co E r i) = n (e'.co E r' i') → e = e' ∧ r = r' ∧ i = i' := fun h =>
    (co_inj G hP he he' h).imp_right fun _ => by omega
  refine ⟨fun _ _ => ⟨c, ?_⟩, fun o o' => ⟨fun h => c (sm2.1 (F.inj id id o o' h)).2.1, ?_⟩,
    fun o o' => ⟨fun h => c (sm2.1 (F.inj id id o o' h)).2.2, ?_⟩, fun _ _ => ⟨γ_inj G hP he he', ?_⟩,
    fun o o' => ⟨fun h => same_rk G hP he he' (F.inj id id o o' h), ?_⟩,
    fun o o' => ⟨fun h => B_same hP G he he' hj hj' o (F.inj (by rw [B_eq]; exact id) (by rw [B_eq]; exact id) o o' h), ?_⟩,
    fun o o' => ⟨fun h => ?_, ?_⟩, fun o o' => ⟨fun h => tx_same hP G he he' o (F.inj id id o o' h), ?_⟩⟩
  iterate 3 rintro ⟨rfl, rfl, rfl⟩; rfl
  iterate 3 rintro ⟨rfl, rfl⟩; rfl
  · have k : ¬ Kn n (e.op P E j).B := fun k => o ((rest_open G hP he hj).2 k)
    exact B_same hP G he he' hj hj' (fun o => k (F.known o)) (F.inj' k (List.cons.inj (F.inj id id o o' h).2).1)
  · rintro ⟨rfl, rfl⟩; rfl
  · rintro rfl; rfl
end PrunedLedger.LedgerResults
