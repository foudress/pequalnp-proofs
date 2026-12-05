import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160401_aux

theorem PEqualNP.Outside.L_meta_160401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215048920596480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160401_aux.witness, PEqualNP.Outside.L_meta_160401_aux.basis, by decide, ?_⟩
  decide +kernel
