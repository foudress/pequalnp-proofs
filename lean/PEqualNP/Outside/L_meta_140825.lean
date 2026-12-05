import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140825_aux

theorem PEqualNP.Outside.L_meta_140825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223231295071453184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140825_aux.witness, PEqualNP.Outside.L_meta_140825_aux.basis, by decide, ?_⟩
  decide +kernel
