import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168908_aux

theorem PEqualNP.Outside.L_meta_168908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687997184835584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168908_aux.witness, PEqualNP.Outside.L_meta_168908_aux.basis, by decide, ?_⟩
  decide +kernel
