import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165970_aux

theorem PEqualNP.Outside.L_meta_165970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357137812522066144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165970_aux.witness, PEqualNP.Outside.L_meta_165970_aux.basis, by decide, ?_⟩
  decide +kernel
