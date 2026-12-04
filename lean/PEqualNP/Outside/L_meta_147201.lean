import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147201_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147201_aux

theorem PEqualNP.Outside.L_meta_147201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155576635162495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147201_aux.witness, PEqualNP.Outside.L_meta_147201_aux.basis, by decide, ?_⟩
  decide +kernel
