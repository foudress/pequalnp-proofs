import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140760_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140760_aux

theorem PEqualNP.Outside.L_meta_140760 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036796837888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140760_aux.witness, PEqualNP.Outside.L_meta_140760_aux.basis, by decide, ?_⟩
  decide +kernel
