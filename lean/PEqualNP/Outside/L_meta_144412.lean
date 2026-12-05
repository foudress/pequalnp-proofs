import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144412_aux

theorem PEqualNP.Outside.L_meta_144412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47888859591746218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_144412_aux.witness, PEqualNP.Outside.L_meta_144412_aux.basis, by decide, ?_⟩
  decide +kernel
