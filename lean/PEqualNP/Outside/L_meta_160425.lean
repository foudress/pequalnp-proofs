import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [3, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160425_aux

theorem PEqualNP.Outside.L_meta_160425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967409170775808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160425_aux.witness, PEqualNP.Outside.L_meta_160425_aux.basis, by decide, ?_⟩
  decide +kernel
