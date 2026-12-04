import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147175_aux

theorem PEqualNP.Outside.L_meta_147175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969068800667340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147175_aux.witness, PEqualNP.Outside.L_meta_147175_aux.basis, by decide, ?_⟩
  decide +kernel
