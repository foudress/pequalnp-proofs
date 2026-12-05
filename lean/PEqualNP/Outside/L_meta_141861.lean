import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141861_aux

theorem PEqualNP.Outside.L_meta_141861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17813978668686866295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141861_aux.witness, PEqualNP.Outside.L_meta_141861_aux.basis, by decide, ?_⟩
  decide +kernel
