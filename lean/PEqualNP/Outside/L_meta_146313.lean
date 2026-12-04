import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146313_aux

theorem PEqualNP.Outside.L_meta_146313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70633657776926960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146313_aux.witness, PEqualNP.Outside.L_meta_146313_aux.basis, by decide, ?_⟩
  decide +kernel
