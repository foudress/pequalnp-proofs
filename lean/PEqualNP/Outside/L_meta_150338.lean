import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150338_aux

theorem PEqualNP.Outside.L_meta_150338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036796880896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150338_aux.witness, PEqualNP.Outside.L_meta_150338_aux.basis, by decide, ?_⟩
  decide +kernel
