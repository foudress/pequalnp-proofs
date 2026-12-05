import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141815_aux

theorem PEqualNP.Outside.L_meta_141815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699976786066853632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141815_aux.witness, PEqualNP.Outside.L_meta_141815_aux.basis, by decide, ?_⟩
  decide +kernel
