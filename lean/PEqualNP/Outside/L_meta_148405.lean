import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148405_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148405_aux

theorem PEqualNP.Outside.L_meta_148405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6727814890474831871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148405_aux.witness, PEqualNP.Outside.L_meta_148405_aux.basis, by decide, ?_⟩
  decide +kernel
