import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149284_aux

theorem PEqualNP.Outside.L_meta_149284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940238653388785664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149284_aux.witness, PEqualNP.Outside.L_meta_149284_aux.basis, by decide, ?_⟩
  decide +kernel
