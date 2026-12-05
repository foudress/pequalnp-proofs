import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158390_aux

theorem PEqualNP.Outside.L_meta_158390 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266423929678506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158390_aux.witness, PEqualNP.Outside.L_meta_158390_aux.basis, by decide, ?_⟩
  decide +kernel
