import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143427_aux

theorem PEqualNP.Outside.L_meta_143427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (528899551606015831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143427_aux.witness, PEqualNP.Outside.L_meta_143427_aux.basis, by decide, ?_⟩
  decide +kernel
