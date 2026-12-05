import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168285_aux

theorem PEqualNP.Outside.L_meta_168285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629994979520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168285_aux.witness, PEqualNP.Outside.L_meta_168285_aux.basis, by decide, ?_⟩
  decide +kernel
