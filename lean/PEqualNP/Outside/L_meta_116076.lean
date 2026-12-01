import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116076

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_116076

theorem PEqualNP.Outside.L_meta_116076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046755 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_116076.C0, PEqualNP.Outside.L_meta_116076.ok0, by decide, by decide, by decide +kernel⟩
