import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141421_aux

theorem PEqualNP.Outside.L_meta_141421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073530635605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141421_aux.witness, PEqualNP.Outside.L_meta_141421_aux.basis, by decide, ?_⟩
  decide +kernel
