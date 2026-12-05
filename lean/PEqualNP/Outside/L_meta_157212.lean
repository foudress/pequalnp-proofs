import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157212_aux

theorem PEqualNP.Outside.L_meta_157212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381209882789887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157212_aux.witness, PEqualNP.Outside.L_meta_157212_aux.basis, by decide, ?_⟩
  decide +kernel
