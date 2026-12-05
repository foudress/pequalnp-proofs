import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152105_aux

theorem PEqualNP.Outside.L_meta_152105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277756040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152105_aux.witness, PEqualNP.Outside.L_meta_152105_aux.basis, by decide, ?_⟩
  decide +kernel
