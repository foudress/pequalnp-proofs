import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149586_aux

theorem PEqualNP.Outside.L_meta_149586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518945268577087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149586_aux.witness, PEqualNP.Outside.L_meta_149586_aux.basis, by decide, ?_⟩
  decide +kernel
