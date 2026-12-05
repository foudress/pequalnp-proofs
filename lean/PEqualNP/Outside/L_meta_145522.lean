import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [0, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145522_aux

theorem PEqualNP.Outside.L_meta_145522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473034666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_145522_aux.witness, PEqualNP.Outside.L_meta_145522_aux.basis, by decide, ?_⟩
  decide +kernel
