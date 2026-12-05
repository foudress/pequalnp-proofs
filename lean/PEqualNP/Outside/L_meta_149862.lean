import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149862_aux

theorem PEqualNP.Outside.L_meta_149862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147413495655694335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149862_aux.witness, PEqualNP.Outside.L_meta_149862_aux.basis, by decide, ?_⟩
  decide +kernel
