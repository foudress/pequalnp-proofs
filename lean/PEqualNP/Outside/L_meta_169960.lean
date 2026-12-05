import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169960_aux

theorem PEqualNP.Outside.L_meta_169960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4340410373518458108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169960_aux.witness, PEqualNP.Outside.L_meta_169960_aux.basis, by decide, ?_⟩
  decide +kernel
