import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149030_aux

theorem PEqualNP.Outside.L_meta_149030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423216640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149030_aux.witness, PEqualNP.Outside.L_meta_149030_aux.basis, by decide, ?_⟩
  decide +kernel
