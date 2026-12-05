import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149619_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149619_aux

theorem PEqualNP.Outside.L_meta_149619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113388280938496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149619_aux.witness, PEqualNP.Outside.L_meta_149619_aux.basis, by decide, ?_⟩
  decide +kernel
