import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170873_aux

theorem PEqualNP.Outside.L_meta_170873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524824830016160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170873_aux.witness, PEqualNP.Outside.L_meta_170873_aux.basis, by decide, ?_⟩
  decide +kernel
