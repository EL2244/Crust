import LinkStatement.HollowCheck
import Proofs.KernelSort
/-! The kernel runs one block with an unproved stamp, under one round of an add-xor-rotate hash; the only file has no row and no block. -/
namespace PrimeDesign.CircuitLink.HollowRun
open KernelDemo (force force_eq build Tb)
def quarter (a b c d m : Nat) : List Mix := [⟨a, b, c, d, m, 16, 12⟩, ⟨a, b, c, d, m + 1, 8, 7⟩]
def round : List Mix := (List.range 4).flatMap (fun i => quarter i (4 + i) (8 + i) (12 + i) (2 * i)) ++
  (List.range 4).flatMap fun i => quarter i (4 + (i + 1) % 4) (8 + (i + 2) % 4) (12 + (i + 3) % 4) (8 + 2 * i)
def P : Arx := ⟨[1, 2, 3, 4], round⟩
def z : Cf := ⟨P.cmp, fun t => num (t + 1)⟩
def E : Env := ⟨fun u => match frame u with | some l => swap (md z (z.cv (tags.idxOf u.1)) l).2 | none => KernelDemo.E.H u, fun _ _ _ _ => true⟩
/-- Run, and log each call with its answer. -/
def go {α : Type} : Pg α → Option α × List (Nat × Call)
  | .done a => (some a, []) | .fail => (none, [])
  | .ask u k => force (E.H u).toNat fun n => let y := go (k (num n)); (y.1, (n, u) :: y.2)
  | .sig _ _ _ _ k | .say _ _ k => go k
theorem go_ok {α : Type} (p : Pg α) : (go p).1 = p.run E ∧ ∀ u, .call u ∈ p.log E → ((E.H u).toNat, u) ∈ (go p).2 := by
  induction p with
  | done | fail => exact ⟨rfl, nofun⟩
  | ask u k ih =>
    simp only [go, force_eq, num, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨(ih _).1, fun v h => (List.mem_cons.mp h).elim (fun e => by cases e; exact List.mem_cons_self) fun h => List.mem_cons_of_mem _ ((ih _).2 v h)⟩
  | sig _ _ _ _ k ih | say _ _ k ih => exact ⟨ih.1, fun v h => ih.2 v ((List.mem_cons.mp h).resolve_left nofun)⟩
def apart (l : List (Nat × Call)) : Bool := let t := build 8 l; l.all fun x => x.1 ≠ 0 ∧ t.look 7 x.1 = some x.2
theorem apart_ok {l L} (h : apart l) (s : ∀ u, Ev.call u ∈ L → ((E.H u).toNat, u) ∈ l) : ¬ Pair E L := by
  replace h := List.all_eq_true.mp h
  rintro ⟨u, hu, e | ⟨y, hy, n, e⟩⟩
  · exact (of_decide_eq_true (h _ (s u hu))).1 (by rw [e]; rfl)
  · have p := (of_decide_eq_true (h _ (s u hu))).2
    have q := (of_decide_eq_true (h _ (s y hy))).2
    rw [e, q] at p; exact n (Option.some.inj p).symm
def none' : Named := ⟨[], [], [], []⟩
def chain : Pg (List Str) := do
  pure (.replicate 10 [0] ++ [ser ⟨⟨⟨[], [(3, 50)], [], 0, true, 50, [5], 6, []⟩, [(7, 8)], 2, 9⟩, [], some ⟨← h .ep [0, 0], ← name cf .tg [7, 8, 9], [], []⟩⟩])
def line : Line := ⟨0, fun _ => 0, [], [], [], []⟩
def head (w : W) : List K := .replicate 6 0 ++ HashSigner.lbs w ++ .replicate 162 0
def entry (d : W) : Entry := ⟨⟨line.f, fun i => if i = 168 then 1 else HashSigner.lb d (i - 169)⟩, 0, []⟩
def last : List (W × W) → Pg W | [s] => h .hd [15, s.1, s.2] | _ => .fail
def tail (r : Res) : Pg W := fixed.bind fun _ => last r.owed
def test (Hi : Hist) : Bool := (go chain).1.any fun bs => let y := go (world cf Hi all bs [] none'); y.1.any fun r => let x := go (tail r); x.1.any fun w =>
  force (hdr z (head (swap w))).2.toNat fun d => apart (y.2 ++ x.2) ∧ r.ch.pool < 0 ∧ (head (swap w)).length = 172 ∧ wd (head (swap w)) 6 = swap w ∧ num d = wd (entry (num d)).pub 1
kclone test
theorem met {d L t l} (h : Met z [(entry d).toNode] L t l) : ∃ u, .call u ∈ L ∧ frame u = some l ∧ t = tags.idxOf u.1 := h.elim id fun ⟨n, hn, _, _, e, _, s⟩ => by
  cases List.mem_singleton.mp hn
  match l, e, s with
  | [_], _, s | [_, _], _, s | _ :: _ :: _ :: _, _, s => obtain ⟨_, q, _⟩ := s _ List.mem_cons_self; exact absurd q (Nat.not_lt_zero _)
theorem swap0 : swap 0 = 0 := by decide +kernel
theorem frames : Frames z E := fun u l e => by simp only [E, e]
theorem run (h1 : test (histFile cf)) : Hollow := by
  simp only [test, Option.any_eq_true, force_eq, decide_eq_true_eq, (go_ok _).1, num, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
  obtain ⟨bs, _, r, hr, w, hw, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨_, f, hw'⟩ := Option.bind_eq_some_iff.mp ((run_bind _ _).symm.trans hw)
  obtain ⟨s, e⟩ : ∃ s, r.owed = [s] := match r.owed, hw' with | [s], _ => ⟨s, rfl⟩ | [], h | _ :: _ :: _, h => nomatch h
  have lg : (tail r).log E = fixed.log E ++ [.call (.hd, [15, s.1, s.2])] := by
    rw [tail, log_bind, f, e]; generalize fixed.log E = x; generalize E = e; rfl
  obtain ⟨d, hd⟩ : ∃ d, (hdr z (head (swap w))).2 = d := ⟨_, rfl⟩
  rw [hd] at a5; rw [e] at hw'
  obtain rfl : E.H (.hd, [15, s.1, s.2]) = w := Option.some.inj hw'
  have np : ¬ Pair E ((world cf (histFile cf) all bs [] none').log E ++ fixed.log E ++ [] ++ r.owed.map fun s => .call (.hd, [15, s.1, s.2])) :=
    apart_ok a1 fun u hu => by
      rw [e, List.append_nil, List.append_assoc, List.map_singleton, ← lg] at hu
      exact List.mem_append.mpr ((List.mem_append.mp hu).imp ((go_ok _).2 u) ((go_ok _).2 u))
  have pr : Proved z (fun _ => #[]) [line] [entry d] := ⟨⟨line, List.mem_cons_self, rfl⟩, ⟨rfl, nofun, nofun⟩, nofun, trivial⟩
  have ow : ∀ s' ∈ r.owed, ∃ l ∈ [head (swap (E.H (.hd, [15, s.1, s.2])))], l.length = 172 ∧ wd l 6 = swap (E.H (.hd, [15, s'.1, s'.2])) ∧
      (hdr z l).2 ∈ [entry d].map (wd ·.pub 1) := fun s' h => by
    cases List.mem_singleton.mp (e ▸ h); exact ⟨_, List.mem_cons_self, a3, a4, List.mem_singleton.mpr (hd.trans a5)⟩
  have tw : ∀ l, ¬ Twin z [entry d] [l] := fun l ⟨a, b, ha, hb, n, _⟩ =>
    have one : ∀ a, Seen z [entry d] [l] a → a = l := fun a h => h.2.elim List.mem_singleton.mp fun ⟨n, hn, m⟩ => by
      cases List.mem_singleton.mp hn; obtain ⟨_, q, _⟩ := m _ List.mem_cons_self; exact absurd q (Nat.not_lt_zero _)
    n ((one a ha).trans (one b hb).symm)
  have cl : ∀ L, ¬ Pair E L → ¬ Clash z [(entry d).toNode] L := fun L np ⟨_, _, m, h⟩ => by
    obtain ⟨u, hu, f, rfl⟩ := met m
    rcases h with h | ⟨_, _, m', n, h⟩
    · exact np ⟨u, hu, .inl (by rw [frames u _ f, h]; exact swap0)⟩
    · obtain ⟨v, hv, g, rfl⟩ := met m'
      exact np ⟨u, hu, .inr ⟨v, hv, fun e => n (by subst e; cases f.symm.trans g; rfl), by rw [frames u _ f, frames v _ g, h]⟩⟩
  have cr : ∀ L, ¬ Pair E L → ¬ Cross z E [(entry d).toNode] L := fun L np ⟨u, v, _, hu, f, g, m, h⟩ => by
    obtain ⟨x, hx, k, t⟩ := met m
    exact np ⟨u, hu, .inr ⟨x, hx, (fun e : u = x => by rw [e, k] at f; cases f), by rw [h, frames v _ g, frames x _ k, t]⟩⟩
  refine ⟨⟨P, z.cv, ⟨0, 0⟩, _, _, E, _, _, all, bs, none', r, frames, fun _ _ _ _ => rfl, hr, pr, ow, tw _, cl _ np, cr _ np, np, a2⟩, fun W => ?_⟩
  obtain ⟨_, _, _, _, F, _⟩ := ((((W.2 P z.cv ⟨0, 0⟩ _ _ E _ _ all bs none' r rfl frames (fun _ _ _ _ => rfl) hr pr fun s h _ _ _ _ _ => ow s h).2.resolve_left
    (tw _)).resolve_left (cl _ np)).resolve_left (cr _ np)).resolve_left np
  exact absurd F.pool.2 (Int.not_le.mpr a2)
end HollowRun
theorem hollow : Hollow := HollowRun.run (histFile.k.eq ▸ HollowRun.test.k.eq ▸ (by decide +kernel : HollowRun.test.k (histFile.k cf) = true))
end PrimeDesign.CircuitLink
