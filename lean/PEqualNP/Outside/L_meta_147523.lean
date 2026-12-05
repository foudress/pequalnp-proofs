import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147523_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147523_aux

theorem PEqualNP.Outside.L_meta_147523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776462675312725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147523_aux.witness, PEqualNP.Outside.L_meta_147523_aux.basis, by decide, ?_⟩
  decide +kernel
