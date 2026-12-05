import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140104_aux

theorem PEqualNP.Outside.L_meta_140104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207128280282169344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140104_aux.witness, PEqualNP.Outside.L_meta_140104_aux.basis, by decide, ?_⟩
  decide +kernel
