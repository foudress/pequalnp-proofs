import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140873_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140873_aux

theorem PEqualNP.Outside.L_meta_140873 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884630253552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140873_aux.witness, PEqualNP.Outside.L_meta_140873_aux.basis, by decide, ?_⟩
  decide +kernel
