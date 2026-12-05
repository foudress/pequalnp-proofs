import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140143_aux

theorem PEqualNP.Outside.L_meta_140143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149085784122061040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140143_aux.witness, PEqualNP.Outside.L_meta_140143_aux.basis, by decide, ?_⟩
  decide +kernel
