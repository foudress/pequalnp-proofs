import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140042_aux

theorem PEqualNP.Outside.L_meta_140042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16763257360191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140042_aux.witness, PEqualNP.Outside.L_meta_140042_aux.basis, by decide, ?_⟩
  decide +kernel
