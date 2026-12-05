import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139793_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139793_aux

theorem PEqualNP.Outside.L_meta_139793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000695107532 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139793_aux.witness, PEqualNP.Outside.L_meta_139793_aux.basis, by decide, ?_⟩
  decide +kernel
