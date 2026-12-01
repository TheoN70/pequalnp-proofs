import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124638

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_124638

theorem PEqualNP.Outside.L_meta_124638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493734 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_124638.C0, PEqualNP.Outside.L_meta_124638.ok0, by decide, by decide, by decide +kernel⟩
