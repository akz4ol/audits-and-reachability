import Farthest
import Storage
namespace CutBound
open Finset Oracle SpaceBound
variable {n : ℕ}
abbrev Node (n : ℕ) := Option (Fin n × Fin (n+1))
def entry (u : Fin n) : Node n := some (u,0)
def port (e : Fin n × Fin n) : Node n × Node n :=
  (some (e.1,e.2.castSucc),entry e.2)
lemma port_inj : Function.Injective (@port n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [port,entry] at h
  exact Prod.ext h.1 h.2

inductive Wire (G : Finset (Fin n × Fin n)) (s : Fin n) : Node n → Node n → Prop
  | root : Wire G s none (entry s)
  | skip (v i : Fin n) : Wire G s (some (v,i.castSucc)) (some (v,i.succ))
  | jump (v i : Fin n) (h : (v,i) ∈ G) : Wire G s (some (v,i.castSucc)) (entry i)

open Classical
noncomputable def network (G : Finset (Fin n × Fin n)) (s : Fin n) :=
  univ.filter fun e : Node n × Node n => Wire G s e.1 e.2

variable (G : Finset (Fin n × Fin n)) (s : Fin n)
@[simp] lemma net {x y} : (x,y) ∈ network G s ↔ Wire G s x y := by simp [network]

lemma rootWire {y} (h : Wire G s none y) : y = entry s := by cases h; rfl

lemma pairWire {v : Fin n} {i : Fin (n+1)} {y} (h : Wire G s (some (v,i)) y) :
    ∃ j : Fin n, i = j.castSucc ∧ (y = some (v,j.succ) ∨ y = entry j) := by
  cases h with
  | skip _ j => exact ⟨j,rfl,.inl rfl⟩
  | jump _ j _ => exact ⟨j,rfl,.inr rfl⟩

lemma walk_ports {P : Node n → Prop} {v : Fin n} (zero : P (entry v))
    (step : ∀ j : Fin n, P (some (v,j.castSucc)) → P (some (v,j.succ))) :
    ∀ i : Fin (n+1), P (some (v,i)) := by
  intro i
  induction i using Fin.induction with
  | zero => exact zero
  | succ i h => exact step i h

def region (G : Finset (Fin n × Fin n)) (s : Fin n) (D : Finset (Fin n × Fin n)) :
    Node n → Prop
  | none => True
  | some (v,_) => paths G D s v

lemma lift_path {D : Finset (Fin n × Fin n)} {v : Fin n} (h : paths G D s v) :
    ∀ i : Fin (n+1), Reach (fun x y => (x,y) ∈ network G s ∧ region G s D y)
       none (some (v,i)) := by
  induction h with
  | root =>
    refine walk_ports (P := Reach (fun x y => (x,y) ∈ network G s ∧ region G s D y) none) (v := s) ?_ ?_
    · exact .step .root ⟨(net G s).mpr .root,Reach.root⟩
    · intro j a; exact .step a ⟨(net G s).mpr (.skip _ _),Reach.root⟩
  | @step u v prev edge ih =>
    have pv : paths G D s v := .step prev edge
    refine walk_ports (P := Reach (fun x y => (x,y) ∈ network G s ∧ region G s D y) none) (v := v) ?_ ?_
    · exact .step (ih v.castSucc) ⟨(net G s).mpr (.jump _ _ edge.1),pv⟩
    · intro j a; exact .step a ⟨(net G s).mpr (.skip _ _),pv⟩

lemma network_live {v : Fin n} (h : paths G ∅ s v) :
    Reach (fun x y => (x,y) ∈ network G s) none (entry v) := by
  have mono : ∀ x, Reach (fun u y => (u,y) ∈ network G s ∧ region G s ∅ y) none x →
      Reach (fun a b => (a,b) ∈ network G s) none x := by
    intro x hx
    induction hx with
    | root => exact .root
    | step _ e ih => exact .step ih e.1
  exact mono _ (lift_path G s h 0)

lemma crosses {D : Finset (Fin n × Fin n)} {x y}
    (h : Wire G s x y) (rx : region G s D x) (ry : ¬ region G s D y) :
    (x,y) ∈ D.image port := by
  cases h with
  | root => exact (ry Reach.root).elim
  | skip => exact (ry rx).elim
  | jump v i e =>
    by_cases f : (v,i) ∈ D
    · exact mem_image.mpr ⟨_,f,rfl⟩
    exact (ry (Reach.step rx ⟨e,f⟩)).elim

lemma edge_witness {F : Finset (Fin n × Fin n)} {a b x : Fin n}
    (h : paths G F s x) (bad : ¬ paths (G.erase (a,b)) F s x) :
    paths G (insert (a,b) F) s a ∧ ¬ paths G (insert (a,b) F) s b ∧ paths G ∅ s b := by
  let D := insert (a,b) F
  have lose : ¬ paths G D s x := by
    intro live
    apply bad
    clear bad h
    induction live with
    | root => exact .root
    | @step y z _ e ih =>
      have d := e.2
      simp only [D,mem_insert,not_or] at d
      exact .step ih ⟨mem_erase.mpr ⟨d.1,e.1⟩,d.2⟩
  have witness : ∀ z, paths G F s z → ¬ paths G D s z →
      paths G D s a ∧ ¬ paths G D s b ∧ paths G F s b := by
    intro z live
    induction live with
    | root => exact fun e => (e .root).elim
    | @step y z prev e ih =>
      intro no
      by_cases q : paths G D s y
      · have same : (y,z) = (a,b) := by
          by_contra ne
          exact no (.step q ⟨e.1,fun f => (mem_insert.mp f).elim ne e.2⟩)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        exact ⟨q,no,.step prev e⟩
      exact ih q
  obtain ⟨p,q,r⟩ := witness _ h lose
  refine ⟨p,q,?_⟩
  clear q p bad lose h witness
  induction r with
  | root => exact .root
  | step _ e ih => exact .step ih ⟨e.1,notMem_empty _⟩
#print axioms edge_witness
#print axioms lift_path
end CutBound
namespace CutBound
open Finset SpaceBound Oracle
variable {n k : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin n)
lemma one_wire : (fromV (network G s) none).card ≤ 1 := by
  have sub : fromV (network G s) none ⊆ {(none,entry s)} := by
    rintro ⟨x,y⟩ h
    obtain ⟨e,rfl'⟩ := mem_filter.mp h
    change x = none at rfl'
    subst x
    exact mem_singleton.mpr (Prod.ext rfl (rootWire G s ((net G s).mp e)))
  simpa using card_le_card sub

lemma two_wire (x : Node n) : (fromV (network G s) x).card ≤ 2 := by
  cases x with
  | none => exact (one_wire G s).trans (by decide)
  | some z =>
    obtain ⟨v,i⟩ := z
    by_cases h : i.val < n
    · let j : Fin n := ⟨i.val,h⟩
      let a : Node n := some (v,i)
      have sub : fromV (network G s) a ⊆ {(a,some (v,j.succ)),(a,entry j)} := by
        rintro ⟨u,w⟩ hw
        obtain ⟨e,eq⟩ := mem_filter.mp hw
        change u = a at eq
        subst u
        obtain ⟨l,hl,alt⟩ := pairWire G s ((net G s).mp e)
        have jl : j = l := by
          have aux := congrArg (fun x : Fin (n+1) => x.val) hl
          exact Fin.ext aux
        subst l
        rcases alt with rfl|rfl <;> simp
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · have emp : fromV (network G s) (some (v,i)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨u,w⟩ hw
        obtain ⟨e,eq⟩ := mem_filter.mp hw
        change u = some (v,i) at eq
        subst u
        obtain ⟨l,hl,_⟩ := pairWire G s ((net G s).mp e)
        exact h (by rw [hl]; exact l.isLt)
      rw [emp]; simp

def needed (k : ℕ) (e : Fin n × Fin n) :=
  ∃ (F : Finset (Fin n × Fin n)) (x : Fin n), F.card ≤ k ∧
    paths G F s x ∧ ¬ paths (G.erase e) F s x

theorem inbound (minimal : ∀ e ∈ G, needed G s k e) (t : Fin n) :
    (G.filter (fun e => e.2 = t)).card ≤ 2^k := by
  classical
  let A := G.filter (fun e => e.2 = t)
  by_cases empty : A.Nonempty
  · obtain ⟨⟨v,u⟩,vhu⟩ := empty
    obtain ⟨vu,ut⟩ := mem_filter.mp vhu
    change u = t at ut
    subst u
    obtain ⟨F,x,_,p,q⟩ := minimal (v,t) vu
    have live := (edge_witness G s p q).2.2
    obtain ⟨U,root,no,bd,prop⟩ := binary_cut (network G s) none (entry t) (by simp [entry])
      (network_live G s live) (one_wire G s) (two_wire G s) k
    have sub : A.image port ⊆ out (network G s) U := by
      intro e he
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
      obtain ⟨ab,bt⟩ := mem_filter.mp hab
      change b = t at bt
      subst b
      obtain ⟨W,z,cap,pre,post⟩ := minimal (a,t) ab
      obtain ⟨before,after,_⟩ := edge_witness G s pre post
      let D := insert (a,t) W
      let R := univ.filter (region G s D)
      have outsub : out (network G s) R ⊆ D.image port := by
        rintro ⟨c,d⟩ eg
        obtain ⟨edge,r,notr⟩ := mem_filter.mp eg
        exact crosses G s ((net G s).mp edge) (mem_filter.mp r).2
          (fun h => notr (mem_filter.mpr ⟨mem_univ _,h⟩))
      have small : (out (network G s) R).card ≤ k+1 :=
        (card_le_card outsub).trans (card_image_le.trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right cap 1)))
      have source : none ∈ R := mem_filter.mpr ⟨mem_univ _,True.intro⟩
      have away : entry t ∉ R := fun h => after (mem_filter.mp h).2
      have good : inside (network G s) none R (some (a,t.castSucc)) := by
        unfold inside R
        simp only [mem_filter,mem_univ,true_and]
        exact lift_path G s before _
      exact mem_filter.mpr ⟨(net G s).mpr (.jump _ _ ab),prop R source away small _ good,no⟩
    have lim := (card_le_card sub).trans bd
    rw [card_image_of_injective _ port_inj] at lim
    exact lim
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp empty]; simp

theorem static_preserver (k : ℕ) :
    ∃ H : Finset (Fin n × Fin n), H ⊆ G ∧ H.card ≤ 2^k*n ∧
      ∀ F : Finset (Fin n × Fin n), F.card ≤ k → ∀ v, paths G F s v → paths H F s v := by
  classical
  let P (H : Finset (Fin n × Fin n)) :=
    ∀ F : Finset (Fin n × Fin n), F.card ≤ k → ∀ v, paths G F s v → paths H F s v
  obtain ⟨H,mem,least⟩ := exists_min_image (G.powerset.filter P) card
    ⟨G,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ _ _ h => h⟩⟩
  obtain ⟨hg,ok⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp hg
  have minimal : ∀ e ∈ H, needed H s k e := by
    intro e he
    by_contra hn
    have valid : P (H.erase e) := by
      intro F hf v h
      by_contra bad
      exact hn ⟨F,v,hf,ok F hf v h,bad⟩
    exact (card_erase_lt_of_mem he).not_ge
      (least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),valid⟩))
  refine ⟨H,sub,?_,ok⟩
  have h := sum_le_sum (s := univ) (fun t _ => inbound H s minimal t)
  have eq : (∑ t, (H.filter (fun e => e.2 = t)).card) = H.card := by
    simpa using sum_fiberwise H Prod.snd (fun _ => (1:ℕ))
  rw [eq] at h
  simpa [mul_comm] using h
#print axioms static_preserver

theorem simultaneous (k d : ℕ) (E : Fin d → Finset (Fin n × Fin n)) :
    ∃ U : Finset (Fin n × Fin n), U.card ≤ n*(2^k*d) ∧
    ∀ j (F : Finset (Fin n × Fin n)), F.card ≤ k → ∀ v,
      paths (U ∩ E j) F s v ↔ paths (E j) F s v :=
  nested_union E s (fun j => static_preserver (E j) s k)

theorem full_decoder {d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n) (k : ℕ) :
    ∃ (B : ℕ) (decode : Msg B → Fin d → Finset (Fin n × Fin n)),
    (B:ℝ) ≤ (7/Real.log 2)*n*(↑(2^k*d : ℕ))*Real.log n ∧
    ∀ E : Fin d → Finset (Fin n × Fin n), ∃ m : Msg B,
    ∀ j (F : Finset (Fin n × Fin n)), F.card ≤ k → ∀ v,
      paths (decode m j) F s v ↔ paths (E j) F s v := by
  obtain ⟨B,read,bound,alg⟩ := decoder_bound hn hd s k
  exact ⟨B,read,bound,fun E => alg E (fun j => static_preserver _ s k)⟩
#print axioms simultaneous
#print axioms full_decoder
