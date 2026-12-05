import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140964_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140964_aux

theorem PEqualNP.Outside.L_meta_140964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000689536938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140964_aux.witness, PEqualNP.Outside.L_meta_140964_aux.basis, by decide, ?_⟩
  decide +kernel
