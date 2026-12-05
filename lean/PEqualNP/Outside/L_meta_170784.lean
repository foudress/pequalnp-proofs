import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170784_aux

theorem PEqualNP.Outside.L_meta_170784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248039566757768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170784_aux.witness, PEqualNP.Outside.L_meta_170784_aux.basis, by decide, ?_⟩
  decide +kernel
